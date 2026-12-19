From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup Constants Interop BuiltinHasattr.
From SnakeEyes.Iris Require Import Contract Effects Keyed Lookup Reference Constants Argument
  OperatorPhase ItemCalls Methods Interop.

(* The same checked presence contract supplies a scalar to the C API
   and an owned Python boolean to the builtin's caller. *)
Module PresenceEntry.
  Import BuiltinPresence.
  Section Box.
    Context {Σ : gFunctors} {W O E : Type}.
    Variable constants : constant_model W O E.
    Variable runtime : W -> option E -> iProp Σ.
    Variable hold : O -> iProp Σ.
    Local Notation result := (api_result O E).

    Definition box_spec (wrap : binding Σ bool result) :=
      (□ ∀ b w, runtime w None -∗ run wrap b (λ out,
        ⌜out = Returned (boolean constants b)⌝ ∗ hold (boolean constants b) ∗ runtime w None))%I.

    Context {H V I : Type}.
    Variable encode : bool -> I.
    Variable get : binding Σ I V.

    Definition from_constant : binding Σ bool result.
    Proof.
      refine {| run := λ b Φ, run get (encode b) (λ _, Φ (Returned (boolean constants b))) |}.
      iIntros (b Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (v) "H". by iApply "Hk".
    Defined.

    Lemma box_constant (owns : H -> O -> iProp Σ) index denotes live address :
      (∀ b : bool, index (encode b) (if b then 2%Z else 1%Z)) ->
      (∀ h x, owns h x -∗ hold x) ->
      constant_spec constants runtime owns index denotes live address true get -∗
      box_spec from_constant.
    Proof.
      intros Hindex Howns. iIntros "#H !>" (b w) "Hw".
      iApply (run_wand get with "(H [] Hw)"); first by iPureIntro; apply Hindex.
      iIntros (v) "Hgot".
      destruct b; iDestruct "Hgot" as "(_ & Hobj & $)";
        iDestruct "Hobj" as (h) "[_ Hh]"; (iSplit; [done|]).
      all: by iApply Howns.
    Qed.
  End Box.

  Section Check.
    Context {Σ : gFunctors} {W O E H : Type}.
    Variable constants : constant_model W O E.
    Variable model : lookup_model W O E.
    Variable runtime : W -> option E -> iProp Σ.
    Variable receiver : H -> O -> iProp Σ.
    Variable hold : O -> iProp Σ.
    Variable valid : W -> O -> Prop.
    Variable inspect : binding Σ (H * H) (api_result bool E).
    Variable wrap : binding Σ bool (api_result O E).

    Lemma run_pair p q x n w :
      valid w n ->
      presence_spec model runtime receiver valid Attribute Propagate inspect -∗
      box_spec constants runtime hold wrap -∗ receiver p x -∗ receiver q n -∗ runtime w None -∗
      run_effect runtime (chain_binding inspect wrap) (p,q) (read constants model x n) w
        (λ out _, receiver p x ∗ receiver q n ∗ success_refs hold out).
    Proof.
      iIntros (Hname) "#Hcheck #Hbox Hp Hq Hw".
      iApply (run_chain with "(Hcheck [] Hp Hq Hw)"); first done.
      - iIntros (e after _) "[$ $]".
      - iIntros (b mid _) "[Hp Hq] Hw". iApply (run_wand with "(Hbox Hw)").
        iIntros (out) "(-> & Hobj & Hw)". iExists mid. iFrame. done.
    Qed.
  End Check.
  Section Positional.
    Context {Σ : gFunctors} {W O E : Type}.
    Variable constants : constant_model W O E.
    Variable model : lookup_model W O E.
    Variable runtime : W -> option E -> iProp Σ.
    Variable hold : O -> iProp Σ.
    Variable valid : W -> O -> Prop.
    Variable bad : list O -> W -> E -> W -> Prop.
    Local Notation args := (O * list O)%type.
    Local Notation result := (api_result O E).
    Local Notation answer := (success_refs hold).
    Variable inspect : binding Σ (O * O) (api_result bool E).
    Variable wrap : binding Σ bool result.
    Variable wrong : binding Σ (list O) result.

    Definition inputs w (raw : list O) :=
      match raw with [_;n] => valid w n | _ => True end.
    Definition operand p x := (⌜p = x⌝ ∗ hold x)%I.
    Definition checks :=
      (presence_spec model runtime operand valid Attribute Propagate inspect ∗
       box_spec constants runtime hold wrap ∗
       □ ∀ raw w, ⌜length raw ≠ 2⌝ -∗ runtime w None -∗
         run_effect runtime wrong raw (reject (bad raw)) w (λ out _, answer out))%I.
    Definition entry : binding Σ args result :=
      dependent_binding (λ arg : args, match arg.2 with
      | [x;n] => reindex_binding (chain_binding inspect wrap) (λ _, (x,n))
      | _ => reindex_binding wrong snd
      end).

    Lemma run_entry f raw w :
      inputs w raw ->
      checks -∗ hold f -∗ positional_refs hold raw -∗ runtime w None -∗
      run_effect runtime entry (f,raw) (positional constants model bad raw) w
        (λ out _, hold f ∗ positional_refs hold raw ∗ answer out).
    Proof.
      iIntros (Hvalid) "(#Hcheck & #Hbox & #Hwrong) Hf Hargs Hw".
      destruct raw as [|x [|n [|y rest]]].
      1,2,4: iApply (run_effect_frame with "Hf"); iApply (run_effect_frame with "Hargs");
        by iApply ("Hwrong" with "[] Hw").
      iEval (rewrite /positional_refs !big_sepL_cons big_sepL_nil) in "Hargs".
      iDestruct "Hargs" as "(Hx & Hn & _)".
      iPoseProof (run_pair constants model runtime operand hold valid inspect wrap
        x n x n w Hvalid with "Hcheck Hbox [Hx] [Hn] Hw") as "H".
      { by iFrame. } { by iFrame. }
      iApply (run_wand (chain_binding inspect wrap) with "H"). iIntros (out) "H".
      iDestruct "H" as (t Hout) "(([_ Hx] & [_ Hn] & Hvalue) & Hw)".
      iExists t. rewrite /positional_refs !big_sepL_cons big_sepL_nil. iFrame. done.
    Qed.

    (* The selected entry borrows the callable and all operands.
       Restrict the selector to string names if the presence binding
       requires that precondition. *)
    Theorem selected {Frame Native} (calls : call_semantics W O E Frame Native) tag :
      (∀ f raw w, resolve calls f raw w = tag -> inputs w raw) ->
      (∀ f raw w r t, resolve calls f raw w = tag ->
        positional constants model bad raw w r t -> enter calls tag f raw w r t) ->
      checks -∗ body_spec calls runtime hold tag entry.
    Proof.
      intros Hvalid Hstep. iIntros "#H !>" (f raw w Htag) "Hf Hargs Hw".
      iPoseProof (run_entry f raw w (Hvalid _ _ _ Htag) with "H Hf Hargs Hw") as "Hrun".
      iApply (run_wand with "Hrun"). iIntros (out) "Hout".
      iDestruct "Hout" as (t Hout) "Hout". iExists t. iFrame. iPureIntro. by apply Hstep.
    Qed.
  End Positional.
End PresenceEntry.
