From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup FilteredLookup BuiltinGetattr Interop.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods OperatorPhase Reference
  FilteredLookup ItemCalls Interop.

(* The valid predicate can restrict the service to known str names.
   With a trivial predicate the service accepts any name and must
   implement the exception on a non-string argument. *)
Module BuiltinAttribute.
  Section Spec.
    Context {Σ : gFunctors} {W O E : Type}.
    Variable m : lookup_model W O E.
    Variable runtime : W -> option E -> iProp Σ.
    Variable hold : O -> iProp Σ.
    Variable valid : W -> O -> Prop.
    Variable raise : list O -> W -> E -> W -> Prop.
    Local Notation args := (O * list O)%type.
    Local Notation result := (api_result O E).
    Local Notation refs := (positional_refs hold).
    Local Notation answer := (success_refs hold).
    Variable read : binding Σ (O * O) result.
    Variable lookup : binding Σ (O * O) (api_result (option O) E).
    Variable retain : binding Σ O unit.
    Variable wrong : binding Σ (list O) result.

    Definition pair (p : O * O) := (hold p.1 ∗ hold p.2)%I.
    Definition inputs w xs :=
      match xs with
      | [_;n] | [_;n;_] => valid w n
      | _ => True
      end.
    Definition bad (xs : list O) := length xs ≠ 2 ∧ length xs ≠ 3.
    Definition checks :=
      (strong_get_spec m Attribute runtime valid pair hold read ∗
       strong_lookup_spec m Attribute runtime valid pair hold lookup ∗
       Reference.retain_spec runtime (λ x a, ⌜a = Some x⌝ ∗ hold x)%I (λ _ x, hold x) retain ∗
       □ ∀ xs w, ⌜bad xs⌝ -∗ runtime w None -∗
         run_effect runtime wrong xs (reject (raise xs)) w (λ out _, answer out))%I.

    (* A present result already carries its owned reference. Only
       an absent result needs a copy, after any exception cleanup. *)
    Definition finish (d : O) : binding Σ (option O) result.
    Proof.
      refine {| run := λ hit Φ, match hit with
        | Some x => Φ (Returned x)
        | None => run retain d (λ _, Φ (Returned d))
        end |}.
      iIntros ([x|] Φ Ψ) "H Hk"; first by iApply "Hk".
      iApply (run_wand with "H"). iIntros (u) "H". by iApply "Hk".
    Defined.
    Definition entry : binding Σ args result :=
      dependent_binding (λ arg : args, match arg.2 with
      | [x;n] => reindex_binding read (λ _, (x,n))
      | [x;n;d] => reindex_binding (chain_binding lookup (finish d)) (λ _, (x,n))
      | _ => reindex_binding wrong snd
      end).

    Lemma run_default x n d w :
      valid w n ->
      checks -∗ pair (x,n) -∗ hold d -∗ runtime w None -∗
      run_effect runtime (chain_binding lookup (finish d)) (x,n) (with_default m x n d) w
        (λ out _, pair (x,n) ∗ hold d ∗ answer out).
    Proof.
      iIntros (Hvalid) "(_ & #Hread & #Hretain & _) Hp Hd Hw".
      iPoseProof (run_effect_frame _ _ _ _ _ _ (hold d)
        with "Hd (Hread [//] Hp Hw)") as "H".
      iApply (run_chain with "H").
      - iIntros (e t _) "(Hd & Hp & _)". by iFrame.
      - iIntros ([y|] mid _) "(Hd & Hp & Hhit) Hw".
        + iExists mid. iFrame. by iPureIntro.
        + iApply (run_wand retain d with "(Hretain [Hd] Hw)").
          { iFrame. by iPureIntro. }
          iIntros (u) "([_ Hd] & Hcopy & Hw)".
          iExists mid. iFrame. by iPureIntro.
    Qed.
    Lemma run_entry f xs w :
      inputs w xs ->
      checks -∗ hold f -∗ refs xs -∗ runtime w None -∗
      run_effect runtime entry (f,xs) (builtin_getattr m raise xs) w
        (λ out _, hold f ∗ refs xs ∗ answer out).
    Proof.
      iIntros (Hvalid) "#H Hf Hxs Hw".
      iPoseProof "H" as "(#Hget & _ & _ & #Hwrong)".
      destruct xs as [|x [|n [|d [|y rest]]]].
      1,2,5: iApply (run_effect_frame with "Hf"); iApply (run_effect_frame with "Hxs");
        by iApply ("Hwrong" with "[] Hw").
      - iEval (rewrite /positional_refs !big_sepL_cons big_sepL_nil) in "Hxs".
        iDestruct "Hxs" as "(Hx & Hn & _)".
        iApply (run_wand read (x,n) with "(Hget [] [Hx Hn] Hw)").
        { done. } { by rewrite /pair; iFrame. }
        iIntros (out) "Hdone".
        iDestruct "Hdone" as (t Hstep) "([ [Hx Hn] Hr] & Hw)".
        iExists t. rewrite /positional_refs !big_sepL_cons big_sepL_nil.
        iFrame. done.
      - iEval (rewrite /positional_refs !big_sepL_cons big_sepL_nil) in "Hxs".
        iDestruct "Hxs" as "(Hx & Hn & Hd & _)".
        iPoseProof (run_default x n d w Hvalid with "H [Hx Hn] Hd Hw") as "Hrun".
        { by rewrite /pair; iFrame. }
        iApply (run_wand (chain_binding lookup (finish d)) with "Hrun").
        iIntros (out) "Hdone".
        iDestruct "Hdone" as (t Hstep) "(([Hx Hn] & Hd & Hr) & Hw)".
        iExists t. rewrite /positional_refs !big_sepL_cons big_sepL_nil.
        iFrame. done.
    Qed.

    (* The selector must establish any name requirement at invocation.
       The callable loan and all argument loans survive on both exits. *)
    Lemma selected {Frame Native} (calls : call_semantics W O E Frame Native) tag :
      (∀ f xs w, resolve calls f xs w = tag -> inputs w xs) ->
      (∀ f xs w r after, resolve calls f xs w = tag ->
        builtin_getattr m raise xs w r after -> enter calls tag f xs w r after) ->
      checks -∗ body_spec calls runtime hold tag entry.
    Proof.
      intros Hvalid Hstep. iIntros "#H !>" (f xs w Htag) "Hf Hxs Hw".
      iPoseProof (run_entry f xs w (Hvalid f xs w Htag) with "H Hf Hxs Hw") as "Hrun".
      iApply (run_wand with "Hrun").
      iIntros (out) "Hdone". iDestruct "Hdone" as (t Hout) "Hdone".
      iExists t. iFrame. iPureIntro. by apply Hstep.
    Qed.
  End Spec.
End BuiltinAttribute.
