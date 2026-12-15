From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result SliceIndices.
From SnakeEyes.Iris Require Import Contract.
Local Open Scope Z_scope.

Section Adjust.
  Context {Σ : gFunctors} {L V : Type}.
  Variable m : Z.
  Variable integer : V -> Z -> Prop.
  Variable number : L -> Z -> iProp Σ.

  (* No Python state is needed. The caller can choose the length after
     user-defined index conversions have completed. *)
  Definition adjust_spec (entry : binding Σ (V * L * L * V) Z) : iProp Σ :=
    (□ ∀ v p q d len raw, ⌜integer v len ∧ 0 <= len⌝ -∗
       ⌜integer d (step raw) ∧ valid_step m (step raw)⌝ -∗
       number p (start raw) -∗ number q (stop raw) -∗
       run entry (v,p,q,d) (λ n, ⌜n = slice_length len raw⌝ ∗
         number p (start (adjusted len raw)) ∗ number q (stop (adjusted len raw))))%I.

  Lemma run_adjust entry v p q d len raw :
    integer v len -> 0 <= len -> integer d (step raw) -> valid_step m (step raw) ->
    adjust_spec entry -∗ number p (start raw) -∗ number q (stop raw) -∗
    run entry (v,p,q,d) (λ n, ⌜0 <= n <= len ∧
      ∀ i, 0 <= i < n -> 0 <= start (adjusted len raw) + i * step raw < len⌝ ∗
      number p (start (adjusted len raw)) ∗ number q (stop (adjusted len raw)))%I.
  Proof.
    iIntros (Hv Hlen Hd Hstep) "#Hapi Hp Hq".
    iPoseProof ("Hapi" $! v p q d len raw with "[] [] Hp Hq") as "Hcall";
      [by auto|by auto|].
    iApply (run_wand with "Hcall"). iIntros (n) "(-> & $ & $)".
    iPureIntro. unfold valid_step in Hstep.
    split; [apply count_bounds|intros i; apply valid_member]; tauto.
  Qed.
End Adjust.

Section Indices.
  Context {Σ : gFunctors} {W O E Handle V L S : Type}.
  Variable model : indices_model W O E.
  Variable m : Z.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : Handle -> O -> iProp Σ.
  Variable integer : V -> Z -> Prop.
  Variable slot : L -> S -> option Z -> iProp Σ.
  Local Notation status := (api_result unit E).

  Definition slots (p : triple L) (old : triple S) (written : triple (option Z)) : iProp Σ :=
    (slot (start p) (start old) (start written) ∗
     slot (stop p) (stop old) (stop written) ∗
     slot (step p) (step old) (step written))%I.

  Definition saved p old := slots p old (Triple None None None).

  Definition unpack_spec (entry : binding Σ (Handle * triple L) status) : iProp Σ :=
    (□ ∀ h p old x args w, ⌜slice_view model w x args⌝ -∗
       receiver h x -∗ saved p old -∗ runtime w None -∗
       run entry (h,p) (λ out, receiver h x ∗ ∃ written after,
         ⌜unpack model m args w out written after⌝ ∗
         slots p old written ∗ runtime after (pending_error out)))%I.

  Definition extended_spec (entry : binding Σ (Handle * V * triple L * L) status) : iProp Σ :=
    (□ ∀ h v p q old size x args len w, ⌜integer v len ∧ 0 <= len⌝ -∗
       ⌜slice_view model w x args⌝ -∗ receiver h x -∗
       saved p old -∗ slot q size None -∗ runtime w None -∗
       run entry (h,v,p,q) (λ out, receiver h x ∗ ∃ written count after,
         ⌜extended model m args len w out written count after⌝ ∗
         slots p old written ∗ slot q size count ∗ runtime after (pending_error out)))%I.

  (* This function's return code and exception indicator are independent. *)
  Definition legacy_spec (entry : binding Σ (Handle * V * triple L) bool) : iProp Σ :=
    (□ ∀ h v p old x args len w, ⌜integer v len ∧ 0 <= len⌝ -∗
       ⌜slice_view model w x args⌝ -∗ receiver h x -∗ saved p old -∗ runtime w None -∗
       run entry (h,v,p) (λ ok, receiver h x ∗ ∃ written next after,
         ⌜legacy model m args len w ok written next after⌝ ∗
         slots p old written ∗ runtime after next))%I.

  Lemma extended_failure_preserves_size entry h v p q old size x args len w :
    integer v len -> 0 <= len -> slice_view model w x args ->
    extended_spec entry -∗ receiver h x -∗ saved p old -∗
    slot q size None -∗ runtime w None -∗
    run entry (h,v,p,q) (λ out, receiver h x ∗ ∃ written count after,
      ⌜extended model m args len w out written count after⌝ ∗
      slots p old written ∗ runtime after (pending_error out) ∗
      match out with Returned _ => slot q size count | Raised _ => slot q size None end)%I.
  Proof.
    iIntros (Hv Hlen Hslice) "#Hapi Hh Hp Hq Hw".
    iPoseProof ("Hapi" $! h v p q old size x args len w with "[] [//] Hh Hp Hq Hw") as "Hcall";
      first by auto.
    iApply (run_wand with "Hcall"). iIntros (out) "[$ H]".
    iDestruct "H" as (written n after He) "(Hp & Hq & Hw)".
    iExists written, n, after. iFrame. iSplit; first done.
    destruct out; first done. destruct He as [_ ->]. done.
  Qed.
End Indices.
