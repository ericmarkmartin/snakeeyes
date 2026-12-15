From Stdlib Require Import List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Collection Tracing
  Protocol SequenceStorage DictWalk DictStorage GraphExtension.

(* A bounded allocator reserves one fresh identity. No reuse follows
   retirement. The class flags include subclasses and custom mappings. *)
Record proxy_config (Id : Type) := ProxyConfig {
  proxy_class : Id;
  candidate : Id;
  type_error : Id;
  memory_error : Id;
  has_subscript : Id -> bool;
  array_class : Id -> bool
}.
Arguments ProxyConfig {Id} _ _ _ _ _ _.
Arguments proxy_class {Id} _.
Arguments candidate {Id} _.
Arguments type_error {Id} _.
Arguments memory_error {Id} _.
Arguments has_subscript {Id} _.
Arguments array_class {Id} _.

Section Proxy.
  Context `{Countable Id}.
  Variable p : proxy_config Id.
  Local Notation state := (dictionary_world Id).
  Local Notation graph w := (sequence_heap (sequence_part w)).
  Local Notation slot := (candidate p).
  Local Notation cls := (proxy_class p).
  Implicit Types (w : state) (x y key : Id) (r : api_result Id Id).

  Definition array_like w x :=
    match graph w !! x with
    | Some (Some d) =>
        match kind d with
        | TupleItems _ => true
        | _ => bool_decide (is_Some (payloads (sequence_part w) !! x)) ||
               array_class p (class_id d)
        end
    | _ => false
    end.

  Definition mapping w x :=
    match graph w !! x with
    | Some (Some d) => bool_decide (is_Some (dictionaries w !! x)) || array_like w x ||
        bool_decide (class_id d = cls) || has_subscript p (class_id d)
    | _ => false
    end.

  Definition accepted w x := mapping w x && negb (array_like w x).

  Definition target w x :=
    match graph w !! x with
    | Some (Some d) =>
        match kind d, extra_edges d with
        | Ordinary,[y] => if bool_decide (class_id d = cls) then Some y else None
        | _,_ => None
        end
    | _ => None
    end.

  Definition record x := ObjectRecord cls Ordinary ∅ [x].
  Definition fresh w := graph w !! slot = None.
  Definition prepared w := fresh w -> is_class (graph w) cls.
  Definition install w x := set_record w slot (Some (record x)).
  Definition reserve w : api_result Id Id :=
    if bool_decide (fresh w) then Returned slot else Raised (memory_error p).
  Definition plan w x := if accepted w x then reserve w else Raised (type_error p).
  Definition commit w x r := match r with Returned _ => install w x | Raised _ => w end.
  Definition after w x := commit w x (plan w x).
  Definition rows w x := target w x ≫= stored_entries w.

  Lemma installed w x : target (install w x) slot = Some x.
  Proof. by rewrite /target /install /= lookup_insert_eq /= bool_decide_true. Qed.

  Lemma occupied w x : ~ fresh (install w x).
  Proof. by rewrite /fresh /install /= lookup_insert_eq. Qed.

  Lemma recorded w x y :
    object_at (graph w) x (record y) -> target w x = Some y.
  Proof. intros Hx. by rewrite /target Hx /= bool_decide_true. Qed.

  Lemma record_edge x : strong_edge (record x) x.
  Proof. right; right; left. by left. Qed.

  Lemma record_ready w x :
    fresh w -> prepared w -> live (graph w) x ->
    record_valid (graph (install w x)) (record x).
  Proof.
    intros Hfresh Hprepared Hlive.
    destruct (Hprepared Hfresh) as (d & bases & Hd & Hb).
    have Hne : slot ≠ cls.
    { intros Heq. rewrite /fresh Heq in Hfresh. rewrite /object_at Hfresh in Hd. discriminate. }
    have Hclass : is_class (graph (install w x)) cls.
    { exists d,bases. by rewrite /object_at /install /= lookup_insert_ne. }
    split.
    - intros y Hedge. rewrite /strong_edge /class_edge /= elem_of_cons elem_of_nil in Hedge.
      destruct Hedge as [[<-|[]]|[(name & Hattr)|[[->|[]]|[]]]].
      + by apply live_class.
      + by rewrite lookup_empty in Hattr.
      + by apply live_insert.
    - intros y [<-|[]]. exact Hclass.
  Qed.

  Lemma reaches_target w rs x :
    object_at (graph w) slot (record x) -> slot ∈ rs -> reaches (graph w) rs x.
  Proof.
    intros Hd Hrs. eapply ReachEdge; [by apply ReachRoot|exact Hd|apply record_edge].
  Qed.

  Lemma rows_installed w x :
    rows (install w x) slot = stored_entries w x.
  Proof. by rewrite /rows installed. Qed.

  Lemma rows_updated w x h xs :
    slot ≠ x -> object_at (graph w) slot (record x) ->
    rows (put_dictionary w x h xs) slot = Some (live_entries xs).
  Proof.
    intros Hne Hd.
    have Hrecord : object_at (graph (put_dictionary w x h xs)) slot (record x).
    { by rewrite /object_at /= lookup_insert_ne; [|congruence]. }
    rewrite /rows (recorded _ _ _ Hrecord). apply updated_entries.
  Qed.

  Lemma rows_retired w : rows (set_record w slot None) slot = None.
  Proof. by rewrite /rows /target /= lookup_insert_eq. Qed.

  Variable base : walk_model state Id Id.
  Definition profile : walk_model state Id Id := {|
    collections := collections base;
    positions := positions base;
    positions_agree := positions_agree base;
    is_string := is_string base;
    keyword_error := keyword_error base;
    capabilities := λ w x check, match check with
      | MappingSubscript => mapping w x | _ => capabilities base w x check
      end;
    list_or_tuple := array_like;
    proxy_target := target;
    proxy_alloc := λ x w out final, out = reserve w /\ final = commit w x out;
    proxy_error := λ _ w e final, e = type_error p /\ final = w
  |}.

  Lemma construct_at w x :
    effect_at (make_proxy profile x) w (plan w x) (after w x).
  Proof.
    intros out final. rewrite /make_proxy /after /plan /accepted /=.
    destruct (mapping w x && negb (array_like w x))%bool.
    - split.
      + by intros [[-> ->] _].
      + intros [-> ->]. split; first done. rewrite /reserve. case_bool_decide; last done.
        by apply installed.
    - split.
      + by intros (e & -> & -> & ->).
      + intros [-> ->]. by exists (type_error p).
  Qed.
End Proxy.
