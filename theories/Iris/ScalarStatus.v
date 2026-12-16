From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Realization OptionalObject StateStep.

(* Keep a scalar across a read of the error indicator. The status
   branch never compares the scalar against its error sentinel. *)
Definition ok {X E} (out : api_result X E) : bool :=
  match out with Returned _ => true | Raised _ => false end.

Section Program.
  Context {Σ : gFunctors} {A D V P X : Type}.
  Variable target : binding Σ A V.
  Variable probe : binding Σ unit P.
  Variable test : P -> bool -> iProp Σ.
  Variable put : binding Σ (D * V) unit.
  Variable denotes : V -> X -> Prop.

  Definition checked (d : D) : binding Σ A bool.
  Proof.
    refine {| run := λ a Φ, run target a (λ v,
      ⌜∃ x, denotes v x⌝ ∗ run probe tt (λ p,
        (test p true ∗ Φ false) ∨
        (test p false ∗ run put (d,v) (λ _, Φ true))))%I |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (v) "[$ H]". iApply (run_wand with "H"). iIntros (p) "[[Ht H]|[Ht H]]".
    - iLeft. iFrame "Ht". by iApply "Hk".
    - iRight. iFrame "Ht". iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_checked d :
    realizable target -> realizable probe -> realizable put -> realizable (checked d).
  Proof.
    iIntros (Htarget Hprobe Hput a Φ) "H".
    iMod (Htarget a _ with "H") as (v) "[_ H]".
    iMod (Hprobe tt _ with "H") as (p) "[[_ H]|[_ H]]".
    - by iExists false.
    - iMod (Hput (d,v) _ with "H") as (_) "H". by iExists true.
  Qed.

  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable cell : D -> X -> iProp Σ.

  Definition put_spec :=
    (□ ∀ d old v x, ⌜denotes v x⌝ -∗ cell d old -∗
      run put (d,v) (λ _, cell d x))%I.

  (* [current] is the cell after the nested call and its callbacks.
     On failure it can differ from the initial contents of the cell. *)
  Lemma run_checked d a w current (out : api_result X E) sentinel (R : iProp Σ) :
    indicator_spec runtime test probe -∗ put_spec -∗
    run target a (λ v, ⌜denotes v (encode_result id sentinel out).1⌝ ∗
      cell d current ∗ runtime w (pending out) ∗ R) -∗
    run (checked d) a (λ success, ⌜success = ok out⌝ ∗
      cell d (encode_result id current out).1 ∗ runtime w (pending out) ∗ R).
  Proof.
    iIntros "#Hprobe #Hput H". iApply (run_wand with "H").
    iIntros (v) "(%Hv & Hd & Hw & HR)".
    iSplit; first by iPureIntro; eexists.
    iApply (run_wand with "(Hprobe Hw)"). iIntros (p) "[Ht Hw]".
    destruct out as [x|e].
    - iRight. iFrame "Ht".
      iPoseProof ("Hput" $! d current v x with "[] Hd") as "H"; first done.
      iApply (run_wand with "H").
      iIntros (_) "Hd". by iFrame.
    - iLeft. by iFrame.
  Qed.
End Program.

(* A representation-independent implementation. The probe only reads
   presence, and the store only sees the encoded word. In particular
   the success branch has no access to the logical tag of the result. *)
Section Implementation.
  Context {Σ : gFunctors} {A D W E X : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable cell : D -> X -> iProp Σ.
  Variable sentinel : X.

  Definition read_state (_ : unit) (s : W * option E) := runtime s.1 s.2.
  Definition inspect := step read_state (λ _ s, present s.2) read_state.
  Definition test_flag x b : iProp Σ := ⌜x = b :> bool⌝%I.
  Definition encoded (v : api_result X E) := (encode_result id sentinel v).1.
  Definition represents v (x : X) := encoded v = x.
  Definition store := step (λ a old, cell a.1 old) (λ _ _, tt)
    (λ a _, cell a.1 (encoded a.2)).

  Lemma inspect_spec : ⊢ indicator_spec runtime test_flag inspect.
  Proof.
    iIntros "!>" (w err) "Hw". iExists (w,err). iFrame. by iIntros "$".
  Qed.

  Lemma store_spec : ⊢ put_spec store represents cell.
  Proof.
    iIntros "!>" (d old v x <-) "Hd". iExists old. iFrame. by iIntros "$".
  Qed.

  Variable invoke : binding Σ A (api_result X E).
  Definition commit := checked invoke inspect test_flag store represents.

  Lemma realize_commit d :
    (∀ p old z, cell p old ==∗ cell p z) -> realizable invoke -> realizable (commit d).
  Proof.
    intros Hupdate Hcall. apply realize_checked; first done.
    - apply realize_step. by iIntros (a s) "$".
    - apply realize_step. iIntros ([p v] old) "H". by iApply Hupdate.
  Qed.

  Lemma run_commit d a w current out (R : iProp Σ) :
    run invoke a (λ v, ⌜v = out⌝ ∗ cell d current ∗ runtime w (pending out) ∗ R) -∗
    run (commit d) a (λ b, ⌜b = ok out⌝ ∗
      cell d (encode_result id current out).1 ∗ runtime w (pending out) ∗ R).
  Proof.
    iIntros "H". iApply (run_checked invoke inspect test_flag store represents runtime cell
      d a w current out sentinel R with "[] []"); [iApply inspect_spec|iApply store_spec|].
    iApply (run_wand with "H"). by iIntros (v) "(-> & $ & $ & $)".
  Qed.
End Implementation.
