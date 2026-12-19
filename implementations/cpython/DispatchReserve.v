From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import NativeLocals NativeInitialize NativeStackStorage
  NativeAdequacy NativeInspect NativeActivation NativeReply NativeFraming NativeGrowth.
From SnakeEyes.CPython Require Import NoArgsSteps VectorServices DispatchStorage.

(* The direct route saves a result after the callback, so it needs
   its inputs back even on error. The fallback is a tail call and
   needs only the ability to release the frame. *)
Lemma protect_dispatch_after c p d slot σ before h current :
  (h = before ∨ extends_heap before h) ->
  (current = function_saved d slot h ∨ extends_heap (function_saved d slot h) current) ->
  heap_state_invariant σ.(st_heap) ->
  dispatch_layout d ->
  frame_storage (dispatch_body c) (vector_values (public_sites c) p)
    σ (ds_parameters d) (ds_locals d) before ->
  dispatch_snapshot c p d slot h current ∧
  activation σ.(st_heap) (callback_heap d slot current) (dispatch_reply c p d slot).
Proof.
  intros Hload Hcurrent Hinv (_ & _ & _ & _ & _ & Hr & Hcount & Hf) Hframe.
  have Ha := proj1 Hframe. have Hl := proj1 (proj2 Hframe).
  eapply (prepare_activation _ _ _ _ _ _ _ _ _ Hinv Hframe).
  intros Σ G. iIntros "Hh Hargs Hlocals".
  have Hloaded : activation before h (λ φ, φ).
  { destruct Hload as [->|?]; [apply no_activation|by apply activates_growth]. }
  iMod (Hloaded _ G with "Hh") as "[Hh _]".
  change (local_values (dispatch_body c)) with ([poison_ptr;poison_ptr;poison_ptr]).
  iEval (rewrite /native_blocks /ds_locals !big_sepL2_cons) in "Hlocals".
  iDestruct "Hlocals" as "((Hr & Hfr) & (Hn & Hfn) & (Hf & Hff) & _)".
  iDestruct (inspect_blocks with "Hh Hargs") as %Ha0.
  iDestruct (inspect_private with "Hh Hf") as %Hf0.
  iMod (store_private _ _ poison_ptr (val_of_loc (selected_slot slot)) eq_refl with "Hh Hf")
    as "[Hh Hf]".
  iDestruct (inspect_blocks with "Hh Hargs") as %Ha1.
  iDestruct (inspect_private with "Hh Hf") as %Hf1.
  iAssert (⌜heap_state_invariant (function_saved d slot h)⌝)%I as %Hfirst.
  { by iDestruct "Hh" as "(% & _)". }
  have Hgrow : activation (function_saved d slot h) current (λ φ, φ).
  { destruct Hcurrent as [->|?]; [apply no_activation|by apply activates_growth]. }
  iMod (Hgrow _ G with "Hh") as "[Hh _]".
  iDestruct (inspect_private with "Hh Hn") as %Hn1.
  destruct slot as [fn|].
  - iModIntro. iSplit; first (iPureIntro; split_and!; try done; discriminate).
    iFrame "Hh". unfold dispatch_reply.
    iApply (observe_save (dispatch_frame c d) (ds_parameters d)
      (vector_values (public_sites c) p) (f_args (dispatch_body c)).*2
      (ds_reply d) void* poison_ptr
      [(ds_count d,it_layout i64); (ds_function d,void*)]
      eq_refl Ha (dispatch_layout_args c p) Hr eq_refl with "Hargs Hr Hfr [Hn Hfn Hf Hff]").
    rewrite /protected_slots !big_sepL_cons big_sepL_nil.
    iSplitL "Hn Hfn"; [|iSplitL; last done].
    + iSplitL "Hn"; last done. iExists poison_ptr. by iFrame.
    + iSplitL "Hf"; last done. iExists (val_of_loc (selected_slot (Some fn))). by iFrame.
  - iMod (store_private _ _ poison_ptr (i2v 0 i64) eq_refl with "Hh Hn") as "[Hh Hn]".
    iDestruct (inspect_blocks with "Hh Hargs") as %Ha2.
    iDestruct (inspect_private with "Hh Hn") as %Hn2.
    iModIntro. iSplit; first (iPureIntro; split_and!; try done; intros _; by split_and!).
    iFrame "Hh". iApply observe_release.
    unfold dispatch_frame, installed. cbn [rf_locs]. rewrite /protected_slots big_sepL_app.
    iSplitL "Hargs"; first by iApply (protect_slots _ _ _ Ha (dispatch_layout_args c p) with "Hargs").
    iApply (protect_slots _ [poison_ptr;i2v 0 i64;val_of_loc NULL_loc] _ Hl).
    + by repeat constructor.
    + rewrite /native_blocks /ds_locals !big_sepL2_cons. by iFrame.
Qed.

Lemma protect_dispatch_at c p d slot σ h current :
  (current = function_saved d slot h ∨ extends_heap (function_saved d slot h) current) ->
  heap_state_invariant σ.(st_heap) ->
  dispatch_layout d ->
  frame_storage (dispatch_body c) (vector_values (public_sites c) p)
    σ (ds_parameters d) (ds_locals d) h ->
  dispatch_snapshot c p d slot h current ∧
  activation σ.(st_heap) (callback_heap d slot current) (dispatch_reply c p d slot).
Proof. apply (protect_dispatch_after c p d slot σ h h current). by left. Qed.

Lemma dispatch_after_lookup c p d slot σ before h :
  (h = before ∨ extends_heap before h) ->
  heap_state_invariant σ.(st_heap) -> dispatch_layout d ->
  frame_storage (dispatch_body c) (vector_values (public_sites c) p)
    σ (ds_parameters d) (ds_locals d) before ->
  dispatch_inputs c p d slot h ∧
  activation σ.(st_heap) (dispatcher_heap d slot h) (dispatch_reply c p d slot).
Proof.
  intros Hload. apply (protect_dispatch_after c p d slot σ before h); [done|by left].
Qed.

Lemma protect_dispatch c p d slot σ h :
  heap_state_invariant σ.(st_heap) ->
  dispatch_layout d ->
  frame_storage (dispatch_body c) (vector_values (public_sites c) p)
    σ (ds_parameters d) (ds_locals d) h ->
  dispatch_inputs c p d slot h ∧
  activation σ.(st_heap) (dispatcher_heap d slot h) (dispatch_reply c p d slot).
Proof. apply protect_dispatch_at. by left. Qed.
