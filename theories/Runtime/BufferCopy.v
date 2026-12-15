From Stdlib Require Import List ZArith Lia ssreflect.
From SnakeEyes.Runtime Require Import Result Effects BufferLayout BufferOrder BufferAccess.
Import ListNotations.
Local Open Scope Z_scope.

Inductive direction := Gather | Scatter.
Inductive copy_error := WrongLength | NoMemory | SmallerDestination | Unsupported.

Definition valid_order order := order = c_order \/ order = f_order \/ order = any_order.

(* 'A' uses the existing order on the fast path. Both slow paths use
   C order for 'A'. The view image is always in [copy_order order g]. *)
Definition transfer_size dir (g : geometry) n order :=
  match dir with
  | Gather => byte_count g
  | Scatter =>
      let clipped := Z.min n (byte_count g) in
      if contiguous order g then clipped
      else clipped / item_bytes g * item_bytes g
  end.

Definition wrong_size dir g n :=
  match dir with Gather => negb (n =? byte_count g) | Scatter => false end.

(* Scatter uses PyBuffer_GetPointer and never reconstructs strides.
   Gather can rebuild C strides when crossing orders. The storage
   interpretation checks addresses, including indirect pointer loads. *)
Definition suitable dir (g : geometry) n order :=
  valid_geometry g /\ (dimensions g <= 64)%nat /\ valid_order order /\ 0 <= n /\
  (dir = Scatter -> contiguous order g = false -> supplied (strides g)).

Lemma transfer_exact g order dir :
  suitable dir g (byte_count g) order -> transfer_size dir g (byte_count g) order = byte_count g.
Proof.
  intros [[Hlen [Hwidth Hg]] [_ [_ [_ Hsafe]]]]. destruct dir; first done.
  unfold transfer_size. rewrite Z.min_id. destruct (contiguous order g) eqn:Hc; first done.
  destruct (shape g) as [axes|].
  - destruct Hg as (_ & _ & _ & Hcount & _). rewrite Hcount.
    rewrite (Z.mul_comm (item_bytes g) (count axes)) (Z.div_mul (count axes) (item_bytes g) ltac:(lia)). reflexivity.
  - destruct Hg as [Hstrides _]. destruct (Hsafe eq_refl eq_refl) as [xs Hxs]. congruence.
Qed.

Lemma transfer_bound dir g n order :
  suitable dir g n order -> wrong_size dir g n = false ->
  0 <= transfer_size dir g n order <= Z.min n (byte_count g).
Proof.
  intros [[Hlen [Hw _]] [_ [_ [Hn _]]]] Hsize.
  destruct dir; cbn [wrong_size transfer_size] in *.
  - rewrite Bool.negb_false_iff Z.eqb_eq in Hsize. lia.
  - destruct (contiguous order g); first lia.
    have Hmod := Z.mod_pos_bound (Z.min n (byte_count g)) (item_bytes g) Hw.
    have Hdiv := Z.div_mod (Z.min n (byte_count g)) (item_bytes g) ltac:(lia).
    have Hnonneg := Z.div_pos (Z.min n (byte_count g)) (item_bytes g) ltac:(lia) Hw.
    nia.
Qed.

Section Image.
  Context {A : Type}.

  Definition overwrite (n : Z) (source target : list A) :=
    firstn (Z.to_nat n) source ++ skipn (Z.to_nat n) target.

  Lemma overwrite_all (xs ys : list A) n :
    Z.of_nat (length xs) = n -> Z.of_nat (length ys) = n -> overwrite n xs ys = xs.
  Proof.
    intros Hx Hy. unfold overwrite. rewrite -Hx Nat2Z.id firstn_all.
    assert (length xs = length ys) as -> by lia. rewrite skipn_all app_nil_r. done.
  Qed.

  Lemma overwrite_length n (xs ys : list A) :
    0 <= n -> n <= Z.of_nat (length xs) -> n <= Z.of_nat (length ys) ->
    length (overwrite n xs ys) = length ys.
  Proof.
    intros Hn Hx Hy. unfold overwrite. rewrite length_app length_firstn length_skipn. lia.
  Qed.

  Definition changed dir n (image flat : list A) :=
    match dir with
    | Gather => (image, overwrite n image flat)
    | Scatter => (overwrite n flat image, flat)
    end.

  Definition outcome_image {E} dir n image flat (out : api_result unit E) :=
    match out with
    | Returned _ => changed dir n image flat
    | Raised _ => (image,flat)
    end.
End Image.

Section Copy.
  Context {W E : Type}.
  Variable fail : copy_error -> W -> E -> W -> Prop.

  (* All temporary allocation precedes the first write. The byte
     updates are accounted for separately from the runtime state. *)
  Definition copy_action dir g n order : effect W unit E :=
    if wrong_size dir g n then reject (fail WrongLength)
    else fun w out after =>
      succeed tt w out after \/
      (contiguous order g = false /\ reject (fail NoMemory) w out after).

  Lemma direct_copy dir g n order w out after :
    wrong_size dir g n = false -> contiguous order g = true ->
    copy_action dir g n order w out after <-> out = Returned tt /\ after = w.
  Proof. intros Hn Hc. unfold copy_action, succeed. rewrite Hn Hc. intuition congruence. Qed.

  Lemma gather_mismatch g n order w out after :
    n <> byte_count g ->
    copy_action Gather g n order w out after <->
    exists e, out = Raised e /\ fail WrongLength w e after.
  Proof. intros Hne. unfold copy_action, wrong_size. by rewrite (proj2 (Z.eqb_neq _ _) Hne). Qed.

  Lemma copy_success dir g n order w after :
    copy_action dir g n order w (Returned tt) after <->
    wrong_size dir g n = false /\ after = w.
  Proof.
    unfold copy_action. destruct (wrong_size dir g n).
    - split; [intros [? [He _]]|intros [He _]]; discriminate.
    - split; [intros [[_ ->]|[_ [? [He _]]]]; [done|discriminate]|].
      intros [_ ->]. left. split; done.
  Qed.

  Definition roundtrip g n : effect W unit E :=
    chain (copy_action Gather g n c_order) (fun _ => copy_action Scatter g n c_order).

  Lemma roundtrip_success g n w after :
    roundtrip g n w (Returned tt) after <-> n = byte_count g /\ after = w.
  Proof.
    unfold roundtrip. rewrite chain_returned. split.
    - intros ([] & mid & Hfirst & Hlast). apply copy_success in Hfirst, Hlast.
      destruct Hfirst as [Hn ->]. unfold wrong_size in Hn.
      rewrite Bool.negb_false_iff Z.eqb_eq in Hn. tauto.
    - intros [-> ->]. exists tt,w. split; apply copy_success; simpl; split; try done.
      unfold wrong_size. by rewrite Z.eqb_refl.
  Qed.
End Copy.

Example packed_partial_item :
  transfer_size Scatter (packed c_order 2 [2;3]) 5 c_order = 5.
Proof. reflexivity. Qed.

Example padded_partial_item :
  transfer_size Scatter (Geometry 12 2 2 (Some [2;3]) (Some [8;2]) None) 5 c_order = 4.
Proof. reflexivity. Qed.
