From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Reference ObjectCall Observation.

(* A null result from an optional lookup may mean absence or an error.
   Only the former permits a fallback before clearing the indicator. *)
Section OptionalObject.
  Context {Σ : gFunctors} {W O E H V Arg X : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : Arg -> X -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Variable lookup : X -> effect W (option O) E.
  Variable fallback : X -> effect W O E.
  Local Notation strong := (optional_owned denotes owns).

  Definition optional_spec (entry : binding Σ Arg V) : iProp Σ :=
    (□ ∀ p x w, input p x -∗ runtime w None -∗
      run entry p (λ v, input p x ∗ ∃ out after,
        ⌜lookup x w out after⌝ ∗ strong (encode_result id None out).1 v ∗
        runtime after (pending out)))%I.

  Variable live : W -> O -> Prop.
  Variable address : W -> O -> H.
  Local Notation borrow := (current_borrow denotes live address).

  Definition borrowed_spec (entry : binding Σ Arg V) :=
    observation_spec runtime input (λ _ _, True%type) fallback
      (λ after out, borrow after (encode_result (@Some O) None out).1) entry.

  Definition promote_spec (entry : binding Σ V V) : iProp Σ :=
    (□ ∀ v obj w err, ⌜borrow w obj v⌝ -∗ runtime w err -∗
      run entry v (λ r, strong obj r ∗ runtime w err))%I.

  Definition acquire (first : binding Σ Arg V) (promote : binding Σ V V) : binding Σ Arg V.
  Proof.
    refine {| run := λ p Φ, run first p (λ v, run promote v Φ) |}.
    iIntros (p Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (v) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  (* Promotion takes place in the world produced by the call. No
     intervening callback can invalidate the returned borrow. *)
  Lemma run_acquire first promote :
    borrowed_spec first -∗ promote_spec promote -∗
    unary_spec runtime input fallback (owned_binding denotes owns (acquire first promote)).
  Proof.
    iIntros "#Hfirst #Hpromote !>" (p x w) "Hp Hw".
    iPoseProof ("Hfirst" $! p x w with "[] Hp Hw") as "H"; first done.
    iApply (run_wand first with "H"). iIntros (v) "[Hp H]".
    iDestruct "H" as (out after Hstep Hv) "Hw".
    iPoseProof ("Hpromote" $! v (encode_result (@Some O) None out).1 after (pending out)
      with "[] Hw") as "H"; first done.
    iApply (run_wand promote with "H"). iIntros (r) "[Href Hw]".
    iExists out. iSplitL "Href"; first by destruct out. iExists after. by iFrame.
  Qed.

  Definition present {Y} (o : option Y) := match o with Some _ => true | None => false end.

  Variable test : V -> bool -> iProp Σ.

  Definition test_spec : iProp Σ :=
    (□ ∀ obj v, strong obj v -∗ test v (present obj) ∗ strong obj v)%I.

  Definition indicator_spec (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ w err, runtime w err -∗
      run entry tt (λ v, test v (present err) ∗ runtime w err))%I.

  Definition on_miss p x w v : iProp Σ :=
    (input p x ∗ owned_post runtime denotes owns
      (chain (lookup x) (λ hit, match hit with Some y => succeed y | None => fallback x end) w) v)%I.

  Lemma run_on_miss get check add p x w :
    optional_spec get -∗ indicator_spec check -∗ test_spec -∗
    unary_spec runtime input fallback (owned_binding denotes owns add) -∗
    input p x -∗ runtime w None -∗
    run get p (λ v,
      (test v true ∗ on_miss p x w v) ∨
      (test v false ∗ run check tt (λ flag,
        (test flag true ∗ ∀ null, ⌜denotes null None⌝ -∗ on_miss p x w null) ∨
        (test flag false ∗ run add p (on_miss p x w)))))%I.
  Proof.
    iIntros "#Hget #Hcheck #Htest #Hadd Hp Hw".
    iApply (run_wand with "(Hget Hp Hw)"). iIntros (v) "[Hp H]".
    iDestruct "H" as (out mid Hstep) "[Href Hw]".
    iDestruct ("Htest" with "Href") as "[Ht Href]". destruct out as [[y|]|e].
    - iLeft. iFrame "Ht Hp". iExists (Returned y), mid. iSplit; last by iFrame.
      iPureIntro. exists (Returned (Some y)), mid. split; first done. split; done.
    - iRight. iFrame "Ht". iApply (run_wand with "(Hcheck Hw)"). iIntros (flag) "[Ht Hw]".
      iRight. iFrame "Ht". iPoseProof ("Hadd" with "Hp Hw") as "H".
      iApply (run_wand add with "H"). iIntros (r) "H". iDestruct "H" as (out) "[Hr H]".
      iDestruct "H" as (after Hfallback) "[Hp Hw]". iFrame "Hp". iExists out, after.
      iSplit; first by iPureIntro; exists (Returned None), mid.
      rewrite -result_reference_equiv. by iFrame.
    - iRight. iFrame "Ht". iApply (run_wand with "(Hcheck Hw)"). iIntros (flag) "[Ht Hw]".
      iLeft. iFrame "Ht". iIntros (null Hnull). iFrame "Hp". iExists (Raised e), mid.
      iSplit; last by iFrame. iPureIntro. exists (Raised e), mid. auto.
  Qed.
End OptionalObject.
