From Stdlib Require Import ssreflect Lia.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Methods Effects.

(* Logical arguments for a call. The values of keywords follow all the
   positional arguments. The key tuple is supplied separately. *)
Record vector_args (Id : Type) := VectorArgs {
  vector_positional : list Id;
  vector_keywords : list (Id * Id)
}.
Arguments VectorArgs {Id} _ _.
Arguments vector_positional {Id} _.
Arguments vector_keywords {Id} _.

Section Arguments.
  Context {Id : Type}.
  Implicit Types (a : vector_args Id) (t : method_target Id).
  Definition vector_keys a := (vector_keywords a).*1.
  Definition vector_values a := vector_positional a ++ (vector_keywords a).*2.
  Definition positional_count a := length (vector_positional a).

  Definition decode_vector (n : nat) (values keys : list Id) :=
    if bool_decide (length values = n + length keys)
    then Some (VectorArgs (take n values) (zip keys (drop n values))) else None.

  Lemma decode_flattened a :
    decode_vector (positional_count a) (vector_values a) (vector_keys a) = Some a.
  Proof.
    destruct a as [pos pairs]. rewrite /decode_vector /vector_keys /vector_values
      /positional_count /= !length_fmap length_app length_fmap bool_decide_true //.
    by rewrite take_app_length drop_app_length zip_fst_snd.
  Qed.

  Lemma decoded_exactly n values keys a :
    decode_vector n values keys = Some a <->
    positional_count a = n /\ vector_values a = values /\ vector_keys a = keys.
  Proof.
    split; last by intros (<- & <- & <-); apply decode_flattened.
    unfold decode_vector. case_bool_decide as Hlen; last done. intros [= <-].
    rewrite /positional_count /vector_values /vector_keys /= length_take.
    have Hdrop : length (drop n values) = length keys by rewrite length_drop; lia.
    rewrite snd_zip ?fst_zip ?take_drop; try lia. split; last done. lia.
  Qed.

  Lemma keyword_position a (i : nat) key value :
    vector_keywords a !! i = Some (key, value) ->
    vector_keys a !! i = Some key /\
    vector_values a !! (positional_count a + i) = Some value.
  Proof.
    intros Hi. rewrite /vector_keys /vector_values /positional_count lookup_app_r; first lia.
    rewrite !list_lookup_fmap. replace (length (vector_positional a) + i -
      length (vector_positional a)) with i by lia. by rewrite Hi.
  Qed.

  Definition method_vector t a :=
    VectorArgs (method_arguments t (vector_positional a)) (vector_keywords a).

  Lemma flattened_method t a :
    vector_values (method_vector t a) = method_arguments t (vector_values a) /\
    vector_keys (method_vector t a) = vector_keys a.
  Proof. by destruct t as [f [x|]]. Qed.

  Lemma decode_prepend f x a :
    decode_vector (S (positional_count a)) (x :: vector_values a) (vector_keys a) =
      Some (method_vector (Target f (Some x)) a).
  Proof. by apply decoded_exactly. Qed.

  (* A method entry with a writable receiver slot may pass on the
     permission only after skipping that receiver. The next call then
     sees the same slot as its prefix. *)
  Definition forwarded_prefix (offset : bool) (x : Id) t :=
    match leading_argument t with None => if offset then Some x else None | Some _ => None end.

  Lemma forward_method offset f x a :
    vector_values (method_vector (Target f (Some x)) a) = x :: vector_values a /\
    forwarded_prefix offset x (Target f (Some x)) = None /\
    vector_values (method_vector (Target f None) a) = vector_values a /\
    forwarded_prefix offset x (Target f None) = if offset then Some x else None.
  Proof. done. Qed.

  Definition vector_members (names : option Id) a :=
    vector_values a ++ match names with None => [] | Some obj => obj :: vector_keys a end.

  Lemma members_prepend f x names a :
    vector_members names (method_vector (Target f (Some x)) a) = x :: vector_members names a.
  Proof. done. Qed.
End Arguments.

Section Validity.
  Context {Key : Type} `{Countable Id}.
  Implicit Types (h : object_heap Id) (a : vector_args Id) (names : option Id).

  Definition names_tuple h names a :=
    match names with
    | None => vector_keys a = []
    | Some x => exists d, object_at h x d /\ kind d = TupleItems (vector_keys a)
    end.

  (* key_of recognizes admissible strings and maps equal names to equal
     keys. Two different object identities can denote the same name. *)
  Variable key_of : Id -> option Key.

  Definition valid_vector h names a :=
    Forall (live h) (vector_values a) /\ names_tuple h names a /\
    None ∉ (key_of <$> vector_keys a) /\ NoDup (key_of <$> vector_keys a).

  Lemma keyword_unique h names a (i j : nat) x y :
    valid_vector h names a -> vector_keys a !! i = Some x ->
    vector_keys a !! j = Some y -> key_of x = key_of y -> i = j.
  Proof.
    intros (_ & _ & _ & Huniq) Hi Hj Hsame. eapply NoDup_lookup; first exact Huniq.
    - exact (list_lookup_fmap_Some_2 key_of _ _ _ Hi).
    - rewrite Hsame. exact (list_lookup_fmap_Some_2 key_of _ _ _ Hj).
  Qed.

  Lemma known_keyword h names a (i : nat) x :
    valid_vector h names a -> vector_keys a !! i = Some x -> exists key, key_of x = Some key.
  Proof.
    intros (_ & _ & Hknown & _) Hi. destruct (key_of x) as [key|] eqn:Hkey; first eauto.
    exfalso. apply Hknown. rewrite -Hkey. apply list_elem_of_fmap. exists x.
    split; first done. by eapply list_elem_of_lookup_2.
  Qed.

  Lemma valid_without_names h a :
    valid_vector h None a <->
    vector_keywords a = [] /\ Forall (live h) (vector_positional a).
  Proof.
    destruct a as [values [|pair tail]];
      rewrite /valid_vector /vector_values /names_tuple /vector_keys /=.
    - rewrite right_id_L. split; first by intros [Hv _].
      intros [_ Hv]. rewrite elem_of_nil. split; first done.
      split; first done. split; [intros Hfalse; exact Hfalse|constructor].
    - naive_solver.
  Qed.

  Lemma valid_vector_members h names a :
    heap_closed h -> valid_vector h names a -> Forall (live h) (vector_members names a).
  Proof.
    intros Hclosed (Hvalues & Hnames & _). rewrite /vector_members Forall_app.
    split; first done. destruct names as [obj|]; last done.
    destruct Hnames as (d & Hd & Hkind). constructor; first by exists d.
    apply Forall_lookup. intros i x Hi. by eapply tuple_item_live.
  Qed.

  Lemma valid_prepend h names a f x :
    valid_vector h names (method_vector (Target f (Some x)) a) <->
      live h x /\ valid_vector h names a.
  Proof.
    rewrite /valid_vector (proj1 (flattened_method _ _)) /method_arguments /= Forall_cons.
    destruct names; unfold names_tuple, vector_keys, method_vector; simpl; tauto.
  Qed.
End Validity.

(* A runtime can extend its existing positional method semantics to
   keyword arguments without changing positional-only client proofs. *)
Section Bridge.
  Context {W Slot E : Type} `{Countable Id}.
  Variable model : method_model W Id Slot E.
  Variable with_keywords : Id -> vector_args Id -> effect W Id E.

  Definition vector_function f (a : vector_args Id) :=
    match vector_keywords a with
    | [] => call_function model f (vector_positional a)
    | _ => with_keywords f a
    end.

  Lemma invoke_positional t args :
    vector_function (method_function t) (method_vector t (VectorArgs args [])) =
      invoke_target model args t.
  Proof. done. Qed.
End Bridge.
