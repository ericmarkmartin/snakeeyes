From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectLoop DictWalk DictStorage.

(* The internal dictionary iterator returns the recorded hash and a
   borrowed key. The hash can depend on the precise occupied cell,
   even when another cell contains the same key identity. *)
Record dictionary_view (W O H : Type) := DictionaryView {
  layout : W -> O -> cells O;
  code : W -> O -> Z -> O -> H
}.
Arguments DictionaryView {W O H} _ _.
Arguments layout {W O H} _ _ _.
Arguments code {W O H} _ _ _ _ _.

Section Read.
  Context {W O H : Type}.
  Variable view : dictionary_view W O H.
  Implicit Types (w : W) (src key : O) (pos j : Z) (h : H).

  Definition next w src pos :=
    match dict_next (layout view w src) pos with
    | None => None
    | Some (j,(key,_)) => Some (j,key,code view w src (Z.pred j) key)
    end.

  Definition allowance w src := S (length (layout view w src)).

  Lemma read_progress w src pos j key h :
    (0 <= pos)%Z -> next w src pos = Some (j,key,h) ->
    (pos < j <= Z.of_nat (length (layout view w src)))%Z /\
    (exists value, (key,value) ∈ live_entries (layout view w src)).
  Proof.
    intros Hpos Hnext. have Hprogress := next_progress (layout view w src) pos Hpos.
    rewrite /next in Hnext.
    destruct (dict_next (layout view w src) pos) as [[n [k v]]|] eqn:Hread; last discriminate.
    injection Hnext as -> -> _. split; first exact (proj1 Hprogress). exists v.
    exact (next_cell_member _ _ _ _ _ Hread).
  Qed.
End Read.


Section Transfer.
  Context {W O H E : Type}.
  Variable view : dictionary_view W O H.
  Variable insert : O -> O -> H -> effect W unit E.
  Local Notation pair := (O * O)%type.
  Local Notation result := (api_result unit E).
  Implicit Types (x src key : O) (w mid after : W) (pos j : Z) (h : H) (a : pair).

  (* Re-read the dictionary at each step. An earlier insertion may
     have run arbitrary comparison code and changed the source. *)
  Definition step a pos : effect W (Z + unit) E :=
    λ w, match next view w a.2 pos with
    | None => succeed (inr tt) w
    | Some (j,key,h) => chain (insert a.1 key h) (λ _, succeed (inl j)) w
    end.
  Definition transfer x src := iterate (step (x,src)) 0%Z.

  Lemma advance a pos w j mid :
    step a pos w (Returned (inl j)) mid ->
    exists key h, next view w a.2 pos = Some (j,key,h) /\
      insert a.1 key h w (Returned tt) mid.
  Proof.
    rewrite /step. destruct (next view w a.2 pos) as [[[n key] h]|].
    - rewrite chain_returned. intros ([] & u & Hput & He & ->).
      injection He as ->. by exists key,h.
    - intros [He _]. discriminate.
  Qed.

  Lemma stop_at x src w pos :
    next view w src pos = None ->
    effect_at (iterate (step (x,src)) pos) w (Returned tt) w.
  Proof.
    intros Hend. have Hstep : effect_at (step (x,src) pos) w (Returned (inr tt)) w.
    { intros out after. by rewrite /step /= Hend. }
    exact (iterate_at _ _ _ _ _ Hstep).
  Qed.

  Lemma insert_at x src w pos j key h mid :
    next view w src pos = Some (j,key,h) ->
    effect_at (insert x key h) w (Returned tt) mid ->
    forall out after, iterate (step (x,src)) pos w out after <->
      iterate (step (x,src)) j mid out after.
  Proof.
    intros Hread Hput. apply (iterate_at _ _ _ (Returned (inl j)) mid).
    intros out after. rewrite /step /= Hread. by apply (chain_success_at _ _ _ _ _ _ _ Hput).
  Qed.

  Lemma failure_at x src w pos j key h e mid :
    next view w src pos = Some (j,key,h) ->
    effect_at (insert x key h) w (Raised e) mid ->
    effect_at (iterate (step (x,src)) pos) w (Raised e) mid.
  Proof.
    intros Hread Hput. refine (iterate_at _ _ _ (Raised e) mid _).
    intros out after. rewrite /step /= Hread. by apply chain_error_at.
  Qed.

  Variable admitted : W -> O -> O -> Prop.
  Definition valid a w := admitted w a.1 a.2.
  Definition initial (_ : pair) (_ : W) := 0%Z.
  Definition active a := reached (step a) (initial a) (valid a).

  Lemma position a pos w : active a pos w -> (0 <= pos)%Z.
  Proof.
    intros Hactive. induction Hactive as [w _|pos w j mid _ IH Hstep]; first done.
    destruct (advance a pos w j mid Hstep) as (key & h & Hnext & _).
    destruct (read_progress view w a.2 pos j key h IH Hnext) as [Hj _]. lia.
  Qed.

  (* The bounded implementation covers callbacks that leave the
     number of physical source cells unchanged or reduce it. The
     relation and the guarded implementation do not need this bound. *)
  Definition budget (a : pair * Z) w :=
    (length (layout view w a.1.2) - Z.to_nat a.2)%nat.
  Definition nonexpanding := forall a pos w j key h mid,
    active a pos w -> next view w a.2 pos = Some (j,key,h) ->
    insert a.1 key h w (Returned tt) mid ->
    (length (layout view mid a.2) <= length (layout view w a.2))%nat.

  Lemma decreases a pos w j mid :
    nonexpanding -> active a pos w -> step a pos w (Returned (inl j)) mid ->
    (budget (a,j) mid < budget (a,pos) w)%nat.
  Proof.
    intros Hbound Hactive Hstep.
    destruct (advance a pos w j mid Hstep) as (key & h & Hnext & Hput).
    have Hsize := Hbound a pos w j key h mid Hactive Hnext Hput.
    have Hpos := position _ _ _ Hactive.
    destruct (read_progress view w a.2 pos j key h Hpos Hnext) as [Hj _].
    rewrite /budget /=. lia.
  Qed.
End Transfer.
