From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Number SequenceStorage
  DictStorage HashProbe SetAdd SetRemoval SetStorage SetPrefix LinearSet SetFactory.
From SnakeEyes.Runtime Require Import DictWalk CachedSet.
From SnakeEyes.Runtime Require Import Collections SetFamily CachedSource.
From SnakeEyes.Runtime Require Import Calls Mutation ProbeOrder IdentityTable TableLookup
  MergeSet LinearRemoval.

(* Querying a compact copy uses the newly computed hash. In particular,
   identity alone cannot make a successful lookup in a set whose saved
   hash disagrees. Different keys in this profile compare unequal. *)
Section CachedLookup.
  Context `{Countable Id}.
  Local Notation state := (set_world Id).
  Implicit Types (w : state) (xs rest : cache Id) (x key resident : Id) (i : nat).

  Definition packed (t : hash_table Id) xs :=
    (Z.of_nat (length xs) < capacity t)%Z /\
    (forall i, bucket_index t (Z.of_nat i) =
      match xs !! i with Some _ => Occupied i | None => EmptyBucket end) /\
    (forall i, row t i = compact_row xs i).
  Definition ready w x := registered w x /\ packed (table w x) (saved (table w x)).

  Lemma compact_ready (classes : set_classes Id) target w frozen xs :
    ready (copied classes target w frozen xs) target.
  Proof.
    split; first by eexists; apply copied_at.
    rewrite copied_hashes copied_table. split.
    - change (Z.of_nat (length xs) < space xs)%Z. unfold space. lia.
    - split; [apply index_at|by intros].
  Qed.

  Lemma empty_ready w x :
    registered w x -> ready (cleared w x) x.
  Proof.
    intros Hreg. split; first by apply registered_write.
    rewrite /table /cleared /overwrite (written _ _ _ Hreg).
    split; first done. split; intros []; done.
  Qed.

  Context {maximum : Z}.
  Local Notation hash := (hash_value maximum).
  Variable compute : Id -> effect state hash Id.
  Variable negative : Id.

  Definition probes : probe_protocol state Id nat Id maximum := {|
    order := linear; HashProbe.contents := λ _, table; compute_hash := compute;
    HashProbe.comparison := comparisons negative; local_equal := λ _ _ _ _, None;
    release_key := λ _ _ w after, after = w
  |}.

  Definition storage : table_model state Id Id := {|
    table_family := λ kind w x, kind = SetTable /\ ready w x;
    mutable_set := λ _ _, False; find_key := λ _ _ _ _ _ _, False;
    remove_key := λ _ _ _ _, False; add_key := λ _ _ _ _ _, False;
    empty_set := λ _ _ _, False; pop_key := λ _ _ _ _, False
  |}.
  Definition tables := probed_tables probes storage.
  Local Notation action := (ContainsKey SetTable).
  Implicit Types (h : hash).

  Definition hit xs key h := bool_decide ((key,hash_Z h) ∈ xs).
  Definition found xs key h := if hit xs key h then Some (key,key) else None.

  Lemma resident_step w x key h xs i resident code :
    packed (table w x) xs -> xs !! i = Some (resident,code) ->
    effect_at (probe_step probes SetTable x key h i) w
      (Returned (if bool_decide ((key,hash_Z h) = (resident,code))
        then inr (Some (key,key)) else inl (S i))) w.
  Proof.
    intros [_ [Hidx Hrow]] Hcell. specialize (Hidx i). specialize (Hrow i).
    rewrite Hcell in Hidx. rewrite /compact_row Hcell /= in Hrow.
    have Hplan : plan probes SetTable x key h i w =
      if Z.eqb code (hash_Z h) then
        if identity_key resident key then Immediate (inr (Some (resident,resident)))
        else CompareResident (token (table w x)) i resident
      else Immediate (inl (S i)).
    { rewrite /plan /= Hidx Hrow /inspect_entry /= /identity_key.
      by case_bool_decide; destruct (Z.eqb code (hash_Z h)). }
    destruct (Z.eqb code (hash_Z h)) eqn:Hsame; last first.
    { apply Z.eqb_neq in Hsame. rewrite bool_decide_false.
      - intros [= _ He]. by apply Hsame.
      - by apply immediate_at. }
    apply Z.eqb_eq in Hsame. subst code.
    destruct (identity_key resident key) eqn:Heq.
    - apply bool_decide_eq_true in Heq. subst resident.
      rewrite bool_decide_true; [done|by apply immediate_at].
    - have Hne : (key,hash_Z h) <> (resident,hash_Z h).
      { intros [= Hsame]. subst resident. by rewrite /identity_key bool_decide_true in Heq. }
      rewrite (bool_decide_false _ Hne).
      have Hcmp := equality_at negative w resident key. rewrite Heq in Hcmp.
      have Hcurrent : current_entry probes SetTable x w (token (table w x)) i resident =
        Some (HashEntry resident (hash_Z h) (Some resident)).
      { apply current_exact. by rewrite /= Hrow. }
      have Hstep := compared_at probes SetTable x key h i w _ _ _ false w w Hplan Hcmp ltac:(by intros).
      by rewrite /HashProbe.resume Hcurrent in Hstep.
  Qed.

  Lemma scan_at w x key h xs i rest :
    packed (table w x) xs -> drop i xs = rest ->
    effect_at (probe probes SetTable x key h i) w (Returned (found rest key h)) w.
  Proof.
    intros Hpacked. revert i. induction rest as [|[resident code] rest IH]; intros i Htail.
    - have Hend : xs !! i = None by rewrite -(Nat.add_0_r i) -lookup_drop Htail.
      have Hempty := proj1 (proj2 Hpacked) i. rewrite Hend in Hempty.
      have Hstep : effect_at (probe_step probes SetTable x key h i) w (Returned (inr None)) w.
      { apply immediate_at. by rewrite /plan /= Hempty. }
      intros out after. rewrite (probe_at _ _ _ _ _ _ _ _ _ Hstep).
      done.
    - have Hitem : xs !! i = Some (resident,code) by rewrite -(Nat.add_0_r i) -lookup_drop Htail.
      have Hrest : drop (S i) xs = rest.
      { by rewrite (drop_S _ _ _ Hitem) in Htail; injection Htail. }
      have Hstep := resident_step w x key h xs i resident code Hpacked Hitem.
      intros out after. rewrite (probe_at _ _ _ _ _ _ _ _ _ Hstep).
      have Hiff : (key,hash_Z h) ∈ (resident,code)::rest <->
        (key,hash_Z h) = (resident,code) \/ (key,hash_Z h) ∈ rest by apply elem_of_cons.
      rewrite /found /hit (bool_decide_ext _ _ Hiff) bool_decide_or.
      destruct (bool_decide ((key,hash_Z h) = (resident,code))); first done.
      exact (IH _ Hrest out after).
  Qed.

  Lemma known_at w x key h :
    ready w x -> effect_at (known_hash probes SetTable x key h) w
      (Returned (found (saved (table w x)) key h)) w.
  Proof. intros [_ Hpacked]. exact (scan_at _ _ _ _ _ 0 _ Hpacked eq_refl). Qed.

  Lemma query_at w x key h mid :
    effect_at (compute key) w (Returned h) mid -> ready mid x ->
    effect_at (key_call tables action x key) w
      (Returned (hit (saved (table mid x)) key h)) mid.
  Proof.
    intros Hhash Hready out after. rewrite /tables contains_exact.
    have Hprobe : effect_at (table_lookup probes SetTable x key) w
      (Returned (found (saved (table mid x)) key h)) mid.
    { exact (chain_success_at _ _ _ _ _ _ _ Hhash (known_at _ _ _ h Hready)). }
    have Hlookup := projected_at probes SetTable fst _ _ _ _ _ Hprobe.
    rewrite /contains /resident_lookup (chain_at _ _ _ _ _ Hlookup) /found.
    by destruct (hit (saved (table mid x)) key h).
  Qed.

  Lemma query_error w x key e mid :
    effect_at (compute key) w (Raised e) mid ->
    effect_at (key_call tables action x key) w (Raised e) mid.
  Proof.
    intros Hhash out after. rewrite /tables contains_exact /contains /resident_lookup
      /projected_lookup /table_lookup.
    exact (chain_error_at _ _ _ _ _ (chain_error_at _ _ _ _ _
      (chain_error_at _ _ _ _ _ Hhash)) out after).
  Qed.
End CachedLookup.
