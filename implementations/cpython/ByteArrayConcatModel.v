From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs StringMutation.
From SnakeEyes.CPython Require Import ReservePool ByteArrayConcatChoices.

Local Open Scope Z_scope.

(* Both operands are views of one mutable allocation. The bool denotes
   whether acquiring this operand executes the forwarding callback.
   Returned objects get distinct names, independent of C addresses. *)
Inductive ac_id := ACInput (forward : bool) | ACProduct (i : nat).

Record ac_world := ACWorld {
  ac_head : byte;
  ac_saved : gmap nat (list byte);
  ac_retired : gset nat;
  ac_pool : reserve_world
}.

Definition ac_fresh w : nat := fresh (dom (ac_saved w) ∪ ac_retired w).
Definition ac_final a b w := ac_rewrite b (ac_rewrite a (ac_head w)).
Definition ac_octets (bs : list byte) : text := byte_val <$> bs.

Lemma ac_unused_id w : ac_saved w !! ac_fresh w = None.
Proof.
  apply not_elem_of_dom. have H : ac_fresh w ∉ (dom (ac_saved w) ∪ ac_retired w)
    by unfold ac_fresh; apply is_fresh.
  set_solver.
Qed.

Definition ac_retire i w :=
  ACWorld (ac_head w) (delete i (ac_saved w)) ({[i]} ∪ ac_retired w) (ac_pool w).

Definition ac_release obj (_ : option loc) w after :=
  match obj with
  | ACInput _ => False
  | ACProduct i => is_Some (ac_saved w !! i) ∧ after = ac_retire i w
  end.

Section Model.
  Variable interp : loc.
  Variable xs : list byte.

  Definition ac_image a b w := ac_final a b w :: xs.
  Definition ac_accept a b w :=
    let bs := ac_image a b w in
    ACWorld (ac_final a b w) (<[ac_fresh w := bs ++ bs]> (ac_saved w)) (ac_retired w) (ac_pool w).
  Definition ac_reject a b w :=
    ACWorld (ac_final a b w) (ac_saved w) (ac_retired w) (consume_reserve (ac_pool w)).

  Definition ac_payload kind w obj :=
    match kind, obj with
    | ByteArray, ACInput false => Some (ac_octets (ac_head w :: xs))
    | ByteArray, ACProduct i => ac_octets <$> (ac_saved w !! i)
    | _, _ => None
    end.

  Definition ac_effect kind left right w
      (out : api_result (text * text * ac_id) loc) after :=
    match kind, left, right with
    | ByteArray, ACInput a, ACInput b =>
      match out with
      | Raised e => e = selected_error interp (ac_pool w) ∧ after = ac_reject a b w
      | Returned (s,t,z) =>
        s = ac_octets (ac_image a b w) ∧ t = s ∧
        z = ACProduct (ac_fresh w) ∧ after = ac_accept a b w
      end
    | _, _, _ => False
    end.

  (* The profile enables only concatenation and dropping a private result. *)
  Definition ac_codec : codec_model ac_world ac_id loc := {|
    strings := {| Text.payload := λ _ _, None; exact_string := λ _ _, false;
      utf8_cache := λ _ _, None; utf8_cache_plain := ltac:(intros; discriminate);
      make_text := λ _ _ _ _, False; fail_text := λ _ _ _ _, False;
      xid_start := λ _, false; xid_continue := λ _, false |};
    Codecs.buffer := ac_payload; strict_handler := λ _ _ _, False;
    encode_effect := λ _ _ _ _ _ _, False; decode_effect := λ _ _ _ _ _ _, False;
    copy_effect := λ _ _ _ _ _, False
  |}.

  Definition ac_model : mutation_model ac_world ac_id loc := {|
    codecs := ac_codec; empty := ACInput false; exact_bytes := λ _ _, false;
    append_text := λ _ _ _ _ _, False; copy_buffers := ac_effect;
    release := ac_release; fail := λ _ _ _ _, False;
    interned := λ _ _, None; intern_effect := λ _ _ _ _, False;
    contents := λ _ _ _, None; limit := λ _ _, None;
    writable := λ _ _, false; exported := λ _ _, false;
    write_effect := λ _ _ _ _ _, False; resize_effect := λ _ _ _ _ _ _, False
  |}.

  Local Notation action := (concat ac_model (max_int i64) ByteArray).

  Lemma ac_model_success a b w :
    let bs := ac_image a b w in
    Z.of_nat (length (bs ++ bs)) ≤ max_int i64 ->
    action (ACInput a) (ACInput b) w (Returned (ACProduct (ac_fresh w))) (ac_accept a b w).
  Proof.
    intros bs Hbound. exists (ac_octets bs), (ac_octets bs).
    split; first done. split; first done. split; first done. split.
    - rewrite /character_count /ac_octets -fmap_app length_fmap. done.
    - change (ac_octets <$> (<[ac_fresh w := bs ++ bs]> (ac_saved w) !! ac_fresh w)
        = Some (ac_octets bs ++ ac_octets bs)).
      by rewrite lookup_insert decide_True // /ac_octets -fmap_app.
  Qed.

  Lemma ac_model_failure a b w :
    action (ACInput a) (ACInput b) w
      (Raised (selected_error interp (ac_pool w))) (ac_reject a b w).
  Proof. done. Qed.

  Lemma ac_model_outcomes a b w out after :
    action (ACInput a) (ACInput b) w out after ->
    (out = Returned (ACProduct (ac_fresh w)) ∧ after = ac_accept a b w) ∨
    (out = Raised (selected_error interp (ac_pool w)) ∧ after = ac_reject a b w).
  Proof.
    destruct out as [z|e].
    - intros (s & t & (_ & _ & -> & ->) & _). by left.
    - intros [-> ->]. by right.
  Qed.
End Model.
