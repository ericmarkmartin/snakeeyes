From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects BufferLayout BufferOrder BufferAccess
  BufferCopy CopyData.
From SnakeEyes.Iris Require Import Contract BufferCopy.
From SnakeEyes.CAPI Require Import Binary Binding Ssize BufferLayout Status.
Require SnakeEyes.CAPI.TypeSpec.

Definition transfer_call dir (api : loc) (args : loc * loc * val * val) :=
  let '(p,q,n,code) := args in
  match dir with
  | Gather => Call (Val api) [Val q;Val p;Val n;Val code]
  | Scatter => Call (Val api) [Val p;Val q;Val n;Val code]
  end.

Section Storage.
  Context `{!refinedcG Σ}.

  Definition flat_bytes (p : loc) (data : val) : iProp Σ :=
    (loc_in_bounds p (length data) ∗ p ↦ data)%I.

  (* Each entry grants exactly one item, with separate permissions
     to traverse the indirect pointer cells. The separating conjunction
     restricts this profile to nonoverlapping items. *)
  Fixpoint item_bytes_at (base : loc) (width : nat) (paths : list (list motion))
      (data : val) : iProp Σ :=
    match paths with
    | [] => ⌜data = []⌝%I
    | path :: more =>
        (∃ k p, walk k base path p ∗ ⌜(width <= length data)%nat⌝ ∗
          flat_bytes p (take width data) ∗ item_bytes_at base width more (drop width data))%I
    end.

  Definition physical_image (base : loc) g order data : iProp Σ :=
    if contiguous order g then flat_bytes base data
    else item_bytes_at base (Z.to_nat (item_bytes g)) (item_paths order g) data.

  Lemma item_extent base width paths data :
    item_bytes_at base width paths data -∗ ⌜length data = (length paths * width)%nat⌝.
  Proof.
    revert data. induction paths as [|path more IH]; intros data.
    - iIntros (->). done.
    - iDestruct 1 as (k p) "(_ & %Hlen & _ & Hmore)".
      iDestruct (IH with "Hmore") as %Htail.
      iPureIntro. rewrite length_drop in Htail. simpl. lia.
  Qed.
End Storage.

Section Copy.
  Context `{!refinedcG Σ} {W B E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable fail : copy_error -> W -> E -> W -> Prop.
  Variable start : B -> loc.
  (* The binding supplies the remaining descriptor fields, valid format
     strings, export lifetime and bounds on any transient traversal. *)
  Variable auxiliary : loc -> buffer B -> Z -> iProp Σ.

  Definition view_image (p : loc) (b : buffer B) order data : iProp Σ :=
    let g := BufferAccess.layout b in let base := start (base_id b) in
    (geometry_fields p base g ∗
     TypeSpec.integer_field (p +ₗ 32) i32 (bool_to_Z (readonly b)) ∗
     auxiliary p b order ∗ physical_image base g order data)%I.

  Definition transfer_binding dir (api : loc) :=
    int_binding (E := E) status_code (transfer_call dir api).

  Definition transfer_api dir api :=
    transfer_spec fail runtime index_value order_value view_image flat_bytes dir
      (transfer_binding dir api).

  Definition cycle_post p q b n xs ys w v : iProp Σ :=
    let g := BufferAccess.layout b in
    (∃ first mid out after,
      ⌜copy_action fail Gather g n c_order w first mid ∧
       match first with
       | Returned _ => copy_action fail Scatter g n c_order mid out after
       | Raised e => out = Raised e ∧ after = mid
       end⌝ ∗ int_result runtime status_code out after v ∗ view_image p b c_order xs ∗
      flat_bytes q (match first with Returned _ => xs | Raised _ => ys end))%I.

  (* Exact-length calls with a C-contiguous view cannot need a
     temporary allocation. Both calls preserve the runtime world. *)
  Lemma packed_roundtrip (b : buffer B) w :
    contiguous c_order (BufferAccess.layout b) = true ->
    forall out after,
      roundtrip fail (BufferAccess.layout b) (byte_count (BufferAccess.layout b)) w out after ->
      out = Returned tt /\ after = w.
  Proof.
    intros Hc out after (first & mid & Hget & Hput).
    apply direct_copy in Hget; [|unfold wrong_size; by rewrite Z.eqb_refl|done].
    destruct Hget as [-> ->]. apply direct_copy in Hput; done.
  Qed.
End Copy.

Definition copy_api `{!refinedcG Σ} {W O B K T E}
    (m : copy_model W O B K T E) (runtime : W -> option E -> iProp Σ)
    (receiver : loc -> O -> iProp Σ) (api : loc) :=
  copy_spec m (max_int ssize_t) runtime receiver
    (int_binding status_code (λ a : loc * loc, call_pair api a.1 a.2)).
