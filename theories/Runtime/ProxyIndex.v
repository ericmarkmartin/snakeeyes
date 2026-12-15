From Stdlib Require Import ssreflect.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects SequenceStorage
  DictWalk DictStorage IdentityTable DictStorageLookup GraphProxy Lookup LookupProgram.

(* An exact dictionary backed by the linear identity table. A mapping
   proxy keeps one source edge. The base roots count every external and
   reserved handle, excluding the pending indicator. *)
Section Index.
  Context `{Countable Id}.
  Variable p : proxy_config Id.
  Variable key_error : Id.
  Local Notation table := (dictionary_world Id).
  Local Notation graph w := (sequence_heap (sequence_part w)).
  Definition snapshot := (table * gmultiset Id)%type.
  Implicit Types (w : table) (rs : gmultiset Id) (x k v : Id) (s : snapshot).

  Definition exact_table w x := bool_decide (is_Some (dictionaries w !! x)).
  Definition retain rs (value : option Id) :=
    match value with Some item => rs ⊎ {[+ item +]} | None => rs end.
  Definition reserve (a : Id * Id) s : api_result (option Id) Id * snapshot :=
    let value := value_at s.1 a.1 a.2 in
    (Returned value,(s.1,retain s.2 value)).
  Definition is_key_error kind e :=
    match kind with Item => bool_decide (e = key_error) | Attribute => false end.
  Definition program : lookup_program snapshot Id Id := {|
    target s := GraphProxy.target p s.1;
    exact s := exact_table s.1;
    probe := reserve;
    fault _ s := (key_error,s);
    slot _ _ s := (Raised (type_error p),s);
    matches := is_key_error;
    clear _ s := s;
    release v s := (s.1,s.2 ∖ {[+ v +]});
    notify _ s := s
  |}.

  Lemma value_live w x k v :
    heap_closed (graph w) -> dict_consistent w ->
    value_at w x k = Some v -> live (graph w) v.
  Proof.
    intros Hclosed Hdict. rewrite /value_at /search_rows /slots /stored_cells.
    destruct (dictionaries w !! x) as [[header xs]|] eqn:Hx; last discriminate.
    change (option_map snd (find_cell identity_key k xs) = Some v -> live (graph w) v).
    destruct (find_cell identity_key k xs) as [[key old]|] eqn:Hfound; last discriminate.
    intros [= <-]. apply found_resident in Hfound as [_ Hmember].
    have Hlive := dictionary_refs_live w x header xs Hclosed (proj2 (Hdict _ _ _ Hx)).
    exact (Hlive old (proj2 (pair_in_refs xs key old Hmember))).
  Qed.

  Lemma acquired rs v : retain rs (Some v) ∖ {[+ v +]} = rs.
  Proof. simpl. multiset_solver. Qed.

  Lemma current w rs x y k :
    GraphProxy.target p w x = Some y -> exact_table w y = true ->
    optional program x k (w,rs) = reserve (y,k) (w,rs).
  Proof.
    intros Htarget Hexact.
    rewrite /optional /read /ProxyLookup.source /= Htarget Hexact /require /reserve /=.
    destruct (value_at w y k); first done.
    by rewrite /is_key_error /= bool_decide_true.
  Qed.

  Lemma hit w rs x y k v :
    GraphProxy.target p w x = Some y -> exact_table w y = true ->
    value_at w y k = Some v ->
    read program x k (w,rs) = (Returned v,(w,rs ⊎ {[+ v +]})).
  Proof.
    intros Htarget Hexact Hvalue.
    by rewrite /read /ProxyLookup.source /= Htarget Hexact /require /reserve /= Hvalue.
  Qed.

  Lemma miss w rs x y k :
    GraphProxy.target p w x = Some y -> exact_table w y = true ->
    value_at w y k = None ->
    read program x k (w,rs) = (Raised key_error,(w,rs)).
  Proof.
    intros Htarget Hexact Hvalue.
    by rewrite /read /ProxyLookup.source /= Htarget Hexact /require /reserve /= Hvalue.
  Qed.

  Lemma checked w rs x y k policy :
    GraphProxy.target p w x = Some y -> exact_table w y = true ->
    check program policy x k (w,rs) = (Returned (has_key w y k),(w,rs)).
  Proof.
    intros Htarget Hexact.
    rewrite /check (current _ _ _ _ _ Htarget Hexact) /reserve /has_key /=.
    destruct (value_at w y k) as [v|]; last done.
    by rewrite /finish /= acquired.
  Qed.
End Index.
