From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs StringBuffers.
From SnakeEyes.Iris Require Import Contract.
Local Open Scope Z_scope.

Section Buffers.
  Context {Σ : gFunctors} {W O B E H V L : Type}.
  Variable model : buffer_model W O B E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver exclusive : H -> O -> iProp Σ.
  Variable read : B -> text -> V -> iProp Σ -> iProp Σ.
  Variable write : B -> text -> V -> (text -> iProp Σ) -> iProp Σ.
  Variable absent : V -> Prop.
  Variable size : L -> option V -> option Z -> iProp Σ.
  Variable pointer : L -> option V -> option V -> iProp Σ.
  Local Notation result := (api_result (B * text) E).

  Definition borrowed (out : result) after v : iProp Σ :=
    match out with
    | Returned (k,data) => read k data v (runtime after None)
    | Raised e => (⌜absent v⌝ ∗ runtime after (Some e))%I
    end.

  Definition bytes_spec (entry : binding Σ H V) : iProp Σ :=
    (□ ∀ h x w, receiver h x -∗ runtime w None -∗ run entry h (λ v,
       receiver h x ∗ ∃ out after, ⌜bytes_view model x w out after⌝ ∗
       borrowed out after v))%I.

  Definition array_spec (entry : binding Σ H V) : iProp Σ :=
    (□ ∀ h x w data err, ⌜buffer (codecs model) ByteArray w x = Some data⌝ -∗
       receiver h x -∗ runtime w err -∗ run entry h (λ v, receiver h x ∗
         ∃ k, ⌜array_view model w x k data⌝ ∗ read k data v (runtime w err)))%I.

  (* A write loan requires separate permission. Its continuation mediates
     the transition to the updated logical contents at the same address. *)
  Definition mutable_spec (entry : binding Σ H V) : iProp Σ :=
    (□ ∀ h x w data err, ⌜buffer (codecs model) ByteArray w x = Some data ∧ data ≠ []⌝ -∗
       exclusive h x -∗ runtime w err -∗ run entry h (λ v,
         ∃ k, ⌜array_view model w x k data⌝ ∗ write k data v
           (λ new, ∃ after, ⌜updated model x k data w new after⌝ ∗
             exclusive h x ∗ runtime after err)))%I.

  Definition utf8_spec (entry : binding Σ (H * L) V) : iProp Σ :=
    (□ ∀ h q old x w, receiver h x -∗ size q old None -∗ runtime w None -∗
       run entry (h,q) (λ v, receiver h x ∗ ∃ out after,
         ⌜utf8_view model x w out after⌝ ∗
         size q old (if available old then Some (encoded_size out) else None) ∗
         borrowed out after v))%I.

  Definition data_post p old written restore : iProp Σ :=
    match written with
    | None => (pointer p old None ∗ restore)%I
    | Some (k,data) => (∃ v, pointer p old (Some v) ∗ read k data v restore)%I
    end.

  Definition bytes_size_spec (entry : binding Σ (H * L * L) (api_result unit E)) : iProp Σ :=
    (□ ∀ h p q old saved x w, receiver h x -∗ pointer p old None -∗
       size q saved None -∗ runtime w None -∗ run entry (h,p,q) (λ out,
       receiver h x ∗ ∃ written n after,
         ⌜bytes_size model x (available old) (available saved) w out written n after⌝ ∗
         size q saved n ∗ data_post p old written (runtime after (pending_error out))))%I.

  Lemma run_embedded_nul entry h p q old x w data :
    buffer (codecs model) Bytes w x = Some data -> In 0 data ->
    bytes_size_spec entry -∗ receiver h x -∗ pointer p (Some old) None -∗
    size q None None -∗ runtime w None -∗ run entry (h,p,q) (λ out,
      receiver h x ∗ ∃ k e after v, ⌜out = Raised e ∧ fail model EmbeddedNUL w e after⌝ ∗
      pointer p (Some old) (Some v) ∗ read k data v (runtime after (Some e)))%I.
  Proof.
    iIntros (Hb Hnul) "#Hapi Hh Hp Hq Hw".
    iApply (run_wand with "(Hapi Hh Hp Hq Hw)"). iIntros (out) "[$ H]".
    iDestruct "H" as (written n after Hcall) "[_ Hp]".
    destruct (embedded_nul _ _ _ _ _ _ _ _ Hb Hnul Hcall) as (k & e & -> & -> & He).
    iDestruct "Hp" as (v) "[Hp Hread]". iExists k, e, after, v. by iFrame.
  Qed.

  Lemma run_cached_utf8 entry h q x w k data mid :
    utf8_view model x w (Returned (k,data)) mid ->
    utf8_spec entry -∗ receiver h x -∗ size q None None -∗ runtime mid None -∗
    run entry (h,q) (λ v, receiver h x ∗ size q None None ∗ read k data v (runtime mid None))%I.
  Proof.
    iIntros (Hfirst) "#Hapi Hh Hq Hw".
    iApply (run_wand with "(Hapi Hh Hq Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hsecond) "[Hq Hread]".
    destruct (cached_utf8 _ _ _ _ _ _ _ _ Hfirst Hsecond) as [-> ->]. by iFrame.
  Qed.
End Buffers.
