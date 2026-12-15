From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs StringMutation.
From SnakeEyes.Iris Require Import Contract StringMutation.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference Binding Status ObjectCall.

Section Mutation.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : mutation_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition strong_slot (p : loc) obj : iProp Σ :=
    (∃ q, ⌜has_layout_loc p void*⌝ ∗ p ↦ val_of_loc q ∗
          optional_ref owned_ref obj (val_of_loc q))%I.

  Definition append_api kind mode (api : loc) :=
    append_spec model (max_int ssize_t) runtime (strong_slot) (live_argument receiver)
      (λ q y, optional_ref owned_ref y (val_of_loc q)) kind mode
      (projected_binding (λ a : loc * loc, call_pair api a.1 a.2) (λ _, tt)).

  Definition intern_api (api : loc) :=
    intern_spec model runtime strong_slot (projected_binding (call_ptr api) (λ _, tt)).

  Definition concat_api (api : loc) :=
    concat_spec model (max_int ssize_t) runtime receiver
      (object_binding owned_ref (λ a : loc * loc, call_pair api a.1 a.2)).

  (* Uninitialized storage stays private until the last missing position
     is filled or removed. A builder can then recover an ordinary reference. *)
  Variable building : storage -> loc -> O -> cells -> iProp Σ.

  Definition storage_ref kind (p : loc) obj (data : cells) : iProp Σ :=
    if existsb (λ cell, match cell with Some _ => false | None => true end) data
    then building kind p obj data else owned_ref p obj.

  Lemma initialized kind p obj (s : text) :
    storage_ref kind p obj (map Some s) ⊣⊢ owned_ref p obj.
  Proof.
    have Hfull : existsb (λ cell, match cell with Some _ => false | None => true end)
                     (map Some s) = false by induction s; simpl; auto.
    by rewrite /storage_ref Hfull.
  Qed.

  Definition resize_arg kind (p : loc) obj data : iProp Σ :=
    match kind with
    | Characters => (∃ q : loc, ⌜has_layout_loc p void* ∧ q.2 ≠ 0⌝ ∗ p ↦ val_of_loc q ∗
                      storage_ref Characters q obj data)%I
    | MutableBytes => storage_ref MutableBytes p obj data
    end.

  Definition size_value v n := val_to_Z v ssize_t = Some n.
  Definition code_value c ch := val_to_Z c u32 = Some ch.

  Definition resize_api kind (api : loc) :=
    resize_spec model runtime (resize_arg kind) size_value kind
      (int_binding status_code (λ a : loc * val, call_index api a.1 a.2)).

  Definition write_api (api : loc) :=
    write_spec model runtime (storage_ref Characters) size_value code_value
      (int_binding status_code (λ a : loc * val * val, Call (Val api)
        [Val a.1.1; Val a.1.2; Val a.2])).

  Lemma wp_write_last api p i c x s w y data mid ch :
    size_value i (character_count s) -> code_value c ch ->
    resize model Characters x (map Some s) (character_count s + 1) w y data (Returned tt) mid ->
    write_api api -∗ storage_ref Characters p y data -∗ runtime mid None -∗
    WP Call (Val api) [Val p; Val i; Val c] {{ v, ∃ out after,
      int_result runtime status_code out after v ∗
      match out with
      | Returned _ => owned_ref p y ∗ ⌜string_view (strings (codecs model)) after y (s ++ [ch])⌝
      | Raised _ => storage_ref Characters p y data
      end }}.
  Proof.
    iIntros (Hi Hc Hresize) "#Hapi Hp Hw".
    have Hview := proj2 (proj2 Hresize).
    iPoseProof ("Hapi" $! p i c y data (character_count s) ch mid with "[//] [//] [//] Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out) "(%Hstatus & H)".
    iDestruct "H" as (new after Hwrite) "[Hp Hw]".
    iExists out, after. rewrite int_result_equiv. iFrame. iSplit; first done.
    destruct out as [[]|e].
    - destruct (finish_growth _ _ _ _ _ _ _ _ _ _ Hresize Hwrite) as [-> Hs].
      rewrite initialized. by iFrame.
    - destruct Hwrite as [_ H]. destruct (write_error _ _ _ _ _ _) in H.
      + destruct H as [_ ->]. done.
      + destruct H as [Heq _]. discriminate.
  Qed.
End Mutation.
