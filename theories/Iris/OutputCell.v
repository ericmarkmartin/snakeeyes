From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract.

(* The cell belongs to the callee for the duration of the call. A
   relation may describe a value that depends on callbacks as well as
   the logical result. Its representation and the initial bytes are
   private to the binding. *)
Section Output.
  Context {Σ : gFunctors} {H L V R : Type}.
  Variable writable : L -> iProp Σ.
  Variable stored : L -> V -> iProp Σ.

  Definition hide_cell (project : R -> V) (entry : binding Σ (H * L) R) : binding Σ H R.
  Proof.
    refine {| run := λ p Φ, (∀ slot, writable slot -∗
      run entry (p,slot) (λ out, stored slot (project out) ∗ Φ out))%I |}.
    iIntros (p Φ Ψ) "H Hk". iIntros (slot) "Hs". iApply (run_wand with "(H Hs)").
    iIntros (out) "[$ H]". by iApply "Hk".
  Defined.
End Output.

Section Contract.
  Context {Σ : gFunctors} {W O E H L V R : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable writable : L -> iProp Σ.
  Variable stored : L -> V -> iProp Σ.
  Local Notation result := (api_result R E).
  Local Notation operation := (binding Σ (H * L) result).
  Implicit Types (action : O -> W -> result -> V -> W -> Prop)
    (entry : operation) (project : result -> V) (effect : O -> Effects.effect W R E).

  Definition cell_post action p slot x w (out : result) : iProp Σ :=
    (∃ flag after, ⌜action x w out flag after⌝ ∗ receiver p x ∗
      stored slot flag ∗ runtime after (pending_error out))%I.

  Definition cell_spec action entry : iProp Σ :=
    (□ ∀ p slot x w, receiver p x -∗ writable slot -∗ runtime w None -∗
      run entry (p,slot) (cell_post action p slot x w))%I.

  Lemma run_cell action entry p slot x w (Φ : result -> iProp Σ) :
    cell_spec action entry -∗ receiver p x -∗ writable slot -∗ runtime w None -∗
    (∀ out flag after, ⌜action x w out flag after⌝ -∗ receiver p x -∗
      stored slot flag -∗ runtime after (pending_error out) -∗ Φ out) -∗
    run entry (p,slot) Φ.
  Proof.
    iIntros "#Hapi Hp Hs Hw Hk". iApply (run_wand with "(Hapi Hp Hs Hw)").
    iIntros (out) "H". iDestruct "H" as (flag after) "(Ha & Hp & Hs & Hw)".
    by iApply ("Hk" with "Ha Hp Hs Hw").
  Qed.

  Lemma run_cell_known action entry p slot x w out flag after :
    (forall r value last, action x w r value last ->
      r = out /\ value = flag /\ last = after) ->
    cell_spec action entry -∗ receiver p x -∗ writable slot -∗ runtime w None -∗
    run entry (p,slot) (λ r, ⌜r = out⌝ ∗ receiver p x ∗ stored slot flag ∗
      runtime after (pending_error out))%I.
  Proof.
    iIntros (Hknown) "Hapi Hp Hs Hw". iApply (run_cell with "Hapi Hp Hs Hw").
    iIntros (r value last Hstep) "Hp Hs Hw".
    destruct (Hknown r value last Hstep) as (-> & -> & ->). by iFrame.
  Qed.

  (* Local evidence at this receiver and world suffices to use a
     conventional unary rule for one call. *)
  Lemma run_projection action entry effect project p x w :
    (forall out flag after, action x w out flag after ->
      effect x w out after /\ flag = project out) ->
    cell_spec action entry -∗ receiver p x -∗ runtime w None -∗
    run (hide_cell writable stored project entry) p (unary_post runtime receiver effect p x w).
  Proof.
    iIntros (Hprojection) "Hapi Hp Hw". iIntros (slot) "Hs".
    iApply (run_cell with "Hapi Hp Hs Hw"). iIntros (out flag after Hstep) "Hp Hs Hw".
    destruct (Hprojection out flag after Hstep) as [Heffect ->].
    iFrame "Hs". iExists after. by iFrame.
  Qed.

  Theorem cell_projection action entry effect project :
    (forall x w out flag after, action x w out flag after <->
      effect x w out after /\ flag = project out) ->
    cell_spec action entry ⊣⊢
    unary_spec runtime receiver effect (hide_cell writable stored project entry).
  Proof.
    intros Hprojection. iSplit.
    - iIntros "#Hapi !>" (p x w) "Hp Hw".
      iApply (run_projection with "Hapi Hp Hw"). intros. by apply Hprojection.
    - iIntros "#Hapi !>" (p slot x w) "Hp Hs Hw".
      iPoseProof ("Hapi" with "Hp Hw") as "H".
      iApply (run_wand entry with "(H Hs)"). iIntros (out) "[Hs H]".
      iDestruct "H" as (after Hstep) "[Hp Hw]". iExists (project out), after.
      iFrame. iPureIntro. by apply Hprojection.
  Qed.
End Contract.
