From Stdlib Require Import List Bool ZArith Lia ssreflect.
From SnakeEyes.Runtime Require Import Text.
Import ListNotations.
Local Open Scope Z_scope.

(* A runtime may know more than the string's current contents.
   This is the classification needed to describe comparisons after
   a private mutation that keeps the original storage class. *)
Inductive text_storage := StoredASCII | StoredOctets | StoredWide.

Definition canonical_storage (s : text) :=
  if existsb (fun c => 255 <? c) s then StoredWide
  else if existsb (fun c => 127 <? c) s then StoredOctets else StoredASCII.

Definition stored_ascii storage (s bytes : text) :=
  match storage with
  | StoredWide => compare_wide_ascii s bytes
  | _ => compare_text s bytes
  end.

(* A cold non-ASCII row is rejected when the byte count is no
   larger than the Python length. This can distinguish the row from
   the current text even without an embedded zero. *)
Definition uncached_equal (s bytes : text) :=
  if Nat.leb (length bytes) (length s) then 0 else equal_utf8 s bytes.

Definition stored_utf8 storage (cache : option text) (s bytes : text) :=
  match storage, cache with
  | StoredASCII, _ => same_text s bytes
  | _, Some saved => same_text saved bytes
  | _, None => uncached_equal s bytes
  end.

Example private_zero :
  stored_ascii StoredWide [0;1] [97] = 1 /\ stored_ascii StoredOctets [0;1] [97] = -1.
Proof. by split. Qed.

Example private_pair :
  stored_utf8 StoredOctets None [97;98] [97;98] = 0 /\
  stored_utf8 StoredOctets (Some [97;98]) [97;98] [97;98] = 1 /\
  stored_utf8 StoredASCII None [97;98] [97;98] = 1.
Proof. repeat split; reflexivity. Qed.

Lemma stored_ascii_canonical s bytes :
  stored_ascii (canonical_storage s) s bytes = compare_ascii s bytes.
Proof.
  unfold stored_ascii, canonical_storage, compare_ascii.
  destruct (existsb (fun c => 255 <? c) s); first done.
  by destruct (existsb (fun c => 127 <? c) s).
Qed.

Lemma short_ascii s :
  existsb (fun c => 127 <? c) s = false ->
  existsb surrogate s = false /\ flat_map utf8_char s = s.
Proof.
  induction s as [|c s IH]; first done. simpl. rewrite orb_false_iff.
  intros [Hc Hs]. apply Z.ltb_ge in Hc. destruct (IH Hs) as [Hplain Hbytes].
  unfold surrogate, utf8_char.
  by rewrite (proj2 (Z.leb_gt 55296 c) ltac:(lia))
    (proj2 (Z.ltb_lt c 128) ltac:(lia)) Hplain Hbytes.
Qed.

Lemma utf8_extent s :
  (length s + (if existsb (fun c => (127 <? c)%Z) s then 1 else 0)
    <= length (flat_map utf8_char s) <= 4 * length s)%nat.
Proof.
  induction s as [|c s IH]; first done.
  cbn [length flat_map existsb]. rewrite length_app. unfold utf8_char at 1 3.
  destruct (Z.ltb_spec c 128), (Z.ltb_spec 127 c); try lia;
    destruct (c <? 2048), (c <? 65536), (existsb (fun c => 127 <? c) s); cbn [length orb]; lia.
Qed.

Lemma uncached_non_ascii s bytes :
  existsb (fun c => 127 <? c) s = true -> uncached_equal s bytes = equal_utf8 s bytes.
Proof.
  intros H. unfold uncached_equal. destruct (Nat.leb_spec0 (length bytes) (length s)); last done.
  unfold equal_utf8. destruct (existsb surrogate s); first done.
  unfold same_text. destruct (list_eq_dec Z.eq_dec (flat_map utf8_char s) bytes) as [Heq|]; last done.
  pose proof (utf8_extent s) as Hlen. rewrite H in Hlen. subst bytes. lia.
Qed.

Lemma has_wide_byte s :
  existsb (fun c => 255 <? c) s = true -> existsb (fun c => 127 <? c) s = true.
Proof.
  rewrite !existsb_exists. intros [c [Hc H]]. exists c. split; first done.
  apply Z.ltb_lt. apply Z.ltb_lt in H. lia.
Qed.

Section Observations.
  Context {W O E : Type}.
  Variable model : text_model W O E.

  Definition canonical_mode w x :=
    match payload model w x with Some s => canonical_storage s | None => StoredASCII end.

  Definition stored_query (mode : W -> O -> text_storage) (ascii : bool) w x s bytes :=
    if ascii then stored_ascii (mode w x) s bytes
    else stored_utf8 (mode w x) (utf8_cache model w x) s bytes.

  Lemma stored_utf8_canonical w x s bytes :
    string_view model w x s ->
    stored_utf8 (canonical_storage s) (utf8_cache model w x) s bytes =
      equal_utf8_at model w x s bytes.
  Proof.
    intros Hv. unfold canonical_storage.
    destruct (existsb (fun c => 255 <? c) s) eqn:Hw.
    - unfold equal_utf8_at. destruct (utf8_cache model w x); first done.
      exact (uncached_non_ascii s bytes (has_wide_byte s Hw)).
    - destruct (existsb (fun c => 127 <? c) s) eqn:Hi.
      + unfold equal_utf8_at. destruct (utf8_cache model w x); first done.
        exact (uncached_non_ascii s bytes Hi).
      + destruct (short_ascii s Hi) as [Hplain Hbytes].
        rewrite (equal_utf8_plain model w x s bytes Hv Hplain).
        by unfold equal_utf8; rewrite Hplain Hbytes.
  Qed.

  Lemma stored_query_canonical ascii w x s bytes :
    string_view model w x s ->
    stored_query canonical_mode ascii w x s bytes =
      if ascii then compare_ascii s bytes else equal_utf8_at model w x s bytes.
  Proof.
    intros Hv. unfold stored_query, canonical_mode. rewrite (proj1 Hv).
    destruct ascii; [apply stored_ascii_canonical|by apply stored_utf8_canonical].
  Qed.
End Observations.
