From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Ssize BufferLayout BufferFormat.
From SnakeEyes.Iris Require Import Contract BufferLayout.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Binding Ssize CString.
Require SnakeEyes.CAPI.Memory SnakeEyes.CAPI.TypeSpec.

Definition int_value v n := val_to_Z v i32 = Some n.
Definition order_value v n := val_to_Z v u8 = Some n ∧ 0 <= n <= 127.

Definition fill_call (api : loc) (args : val * loc * loc * val * val) : expr :=
  let '(nd,p,q,size,order) := args in
  Call (Val api) [Val nd; Val p; Val q; Val size; Val order].

Section Fields.
  Context `{!refinedcG Σ}.

  (* [] accepts a null array. A nonempty array occupies one allocation. *)
  Fixpoint numbers (frac : Qp) (p : loc) (xs : list Z) : iProp Σ :=
    match xs with
    | [] => emp%I
    | n :: rest =>
       (loc_in_bounds p (8 * length xs) ∗
        (∃ v, ⌜has_layout_loc p (it_layout ssize_t) ∧ index_value v n⌝ ∗ p ↦{frac} v) ∗
        numbers frac (p +ₗ 8) rest)%I
    end.

  Fixpoint number_space (p : loc) (n : nat) : iProp Σ :=
    match n with
    | O => emp%I
    | S rest => (loc_in_bounds p (8 * n) ∗ p ↦|it_layout ssize_t| ∗
                 number_space (p +ₗ 8) rest)%I
    end.

  Lemma numbers_space p xs : numbers 1 p xs -∗ number_space p (length xs).
  Proof.
    revert p. induction xs as [|x rest IH]; intros p; simpl; first by iIntros.
    iIntros "(#Hbounds & Hn & Hrest)". iFrame "Hbounds".
    iSplitL "Hn"; [iApply (number_layout p x with "Hn")|iApply (IH with "Hrest")].
  Qed.

  Definition pointer_cell (p q : loc) : iProp Σ :=
    (∃ v, ⌜has_layout_loc p void* ∧ val_to_loc v = Some q⌝ ∗ p ↦ v)%I.

  Definition array_field (p : loc) (xs : option (list Z)) : iProp Σ :=
    match xs with
    | None => pointer_cell p NULL_loc
    | Some data => (∃ q, ⌜q.2 ≠ 0⌝ ∗ pointer_cell p q ∗ numbers 1 q data)%I
    end.

  (* PyBuffer_FillInfo can point an array into the view itself. There
     is only one copy of the permission for the corresponding field. *)
  Definition inline_array (p cell : loc) (n : Z) (xs : option (list Z)) : iProp Σ :=
    (array_field p xs ∨ (⌜xs = Some [n]⌝ ∗ pointer_cell p cell))%I.

  Definition geometry_fields (p base : loc) (g : geometry) : iProp Σ :=
    (loc_in_bounds p 80 ∗ pointer_cell p base ∗
     number (p +ₗ 16) (byte_count g) ∗ number (p +ₗ 24) (item_bytes g) ∗
     TypeSpec.integer_field (p +ₗ 36) i32 (Z.of_nat (dimensions g)) ∗
     inline_array (p +ₗ 48) (p +ₗ 16) (byte_count g) (shape g) ∗
     inline_array (p +ₗ 56) (p +ₗ 24) (item_bytes g) (strides g) ∗
     array_field (p +ₗ 64) (suboffsets g))%I.

  Fixpoint walk (frac : Qp) (p : loc) (steps : list motion) (target : loc) : iProp Σ :=
    (loc_in_bounds p 0 ∗
     match steps with
     | [] => ⌜target = p⌝
     | Direct d :: rest => walk frac (p +ₗ d) rest target
     | Indirect d extra :: rest =>
         ∃ v r, ⌜has_layout_loc (p +ₗ d) void* ∧ val_to_loc v = Some r⌝ ∗
           (p +ₗ d) ↦{frac} v ∗ loc_in_bounds r 0 ∗ walk frac (r +ₗ extra) rest target
     end)%I.

  Definition strides_api (api : loc) : iProp Σ :=
    (∀ frac, strides_spec (max_int ssize_t) int_value order_value
       (numbers frac) (numbers 1) number_space (projected_binding (fill_call api) (λ _, tt)))%I.

  Definition contiguous_api (api : loc) :=
    contiguous_spec order_value geometry_fields
      (caesium_binding (λ a : loc * val, call_index api a.1 a.2)
         (λ v b, val_to_Z v i32 = Some (bool_to_Z b))).

  Definition pointer_api (api : loc) : iProp Σ :=
    (∀ f k, pointer_spec (max_int ssize_t) geometry_fields (numbers f) (walk k)
      (Memory.pointer_result (λ a : loc * loc, call_pair api a.1 a.2)))%I.
End Fields.

Definition format_api `{!refinedcG Σ} {W O E : Type} (m : format_model W O E)
    (runtime : W -> option E -> iProp Σ) (api : loc) : iProp Σ :=
  (∀ frac, format_spec m (max_int ssize_t) runtime (λ p, cstring_fraction p frac)
     (caesium_binding (call_ptr api)
        (λ v out, index_value v (encode_result ssize_value (-1) out).1)))%I.
