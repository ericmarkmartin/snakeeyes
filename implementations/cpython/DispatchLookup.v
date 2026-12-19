From iris.program_logic Require Import adequacy.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeMachine NativeStart NativeLocals NativeClosed
  NativeFraming NativeActivation NativeReclaim.
From SnakeEyes.CPython Require Import VectorServices.

(* Lookup runs before the count mask, with all eight dispatcher
   slots already allocated. It must preserve that entire heap. *)
Definition slot_query c p := invoke_c (lookup_at c) [val_of_loc p].
Definition lookup_result (σ : state) slot h (v : val) τ :=
  τ.(st_fntbl) = σ.(st_fntbl) ∧ v = val_of_loc (selected_slot slot) ∧
  extends_heap h τ.(st_heap).

Definition lookup_ready c σ p slot :=
  match σ.(st_fntbl) !! lookup_at c with
  | None => True
  | Some _ => ∀ h, extends_heap σ.(st_heap) h ->
      adequate (Λ:=c_lang) NotStuck (slot_query c p) (entry_state σ h) (lookup_result σ slot h)
  end.

Definition lookup_run c σ p slot h t :=
  match σ.(st_fntbl) !! lookup_at c with
  | None => t = h
  | Some _ => native_path (slot_query c p) (entry_state σ h)
      (val_of_loc (selected_slot slot)) (entry_state σ t)
  end.

Lemma lookup_unbound c σ p slot h :
  σ.(st_fntbl) !! lookup_at c = None ->
  lookup_ready c σ p slot ∧ lookup_run c σ p slot h h.
Proof. intros H. by rewrite /lookup_ready /lookup_run H. Qed.

Lemma frame_extends fn vs σ args locals h :
  heap_state_invariant σ.(st_heap) -> frame_storage fn vs σ args locals h ->
  extends_heap σ.(st_heap) h.
Proof.
  intros Hinv (_ & _ & mid & Hlocals & Hargs).
  apply (activated_extends _ _ (λ φ, φ) Hinv). intros Σ G.
  iIntros "H".
  iMod (heap_alloc_new_blocks_upd _ _ _ _ _ Hlocals with "H") as "[H _]".
  iMod (heap_alloc_new_blocks_upd _ _ _ _ _ Hargs with "H") as "[$ _]".
  iModIntro. by iIntros (φ v) "$".
Qed.

Lemma lookup_completion c σ p slot h t :
  lookup_ready c σ p slot -> lookup_run c σ p slot h t ->
  extends_heap σ.(st_heap) h -> t = h ∨ extends_heap h t.
Proof.
  unfold lookup_ready, lookup_run. case_match; last by left.
  intros Hsafe Hrun Hg. right.
  exact (proj2 (proj2 (native_path_result _ _ _ _ _ (Hsafe h Hg) Hrun))).
Qed.
