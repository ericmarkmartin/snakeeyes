From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import ThreadIdentity Threads ThreadSwitch ThreadAPI.
Import ListNotations.

(* The lookup key is a raw native thread identifier. Several registered
   Python states can have that same key, even on a single worker. *)
Fixpoint first_target {T : Type} (key : Z) (order : list (Z * T)) :=
  match order with
  | [] => None
  | (number, t) :: rest => if Z.eqb number key then Some t else first_target key rest
  end.

Lemma target_order {T : Type} key (order : list (Z * T)) t :
  first_target key order = Some t ->
  exists before after, order = before ++ (key,t) :: after /\
    Forall (fun entry => fst entry <> key) before.
Proof.
  induction order as [|[number u] rest IH]; first done.
  simpl. destruct (Z.eqb number key) eqn:Hnumber.
  - apply Z.eqb_eq in Hnumber. intros [= ->]. exists [], rest. split; [by rewrite Hnumber|constructor].
  - apply Z.eqb_neq in Hnumber. intros Hhit. destruct (IH Hhit) as (before & after & -> & Hskip).
    exists ((number,u) :: before), after. split; [done|by constructor].
Qed.

Example repeated_native_id :
  first_target 42 [(3%Z,1); (42%Z,8); (42%Z,5)] = Some 8.
Proof. done. Qed.

Record async_model (W T I O E : Type) := AsyncModel {
  (* Protect any matched state through cleanup and notification. *)
  protected : I -> Z -> W -> Prop;
  snapshot : I -> Z -> W -> W -> Prop;
  search_order : W -> I -> list (Z * T);
  queued : W -> T -> option O;
  exchange : T -> option O -> W -> W -> Prop;
  drop_old : O -> option E -> W -> W -> Prop;
  notify : T -> W -> W -> Prop
}.
Arguments AsyncModel {W T I O E} _ _ _ _ _ _ _.
Arguments protected {W T I O E} _.
Arguments snapshot {W T I O E} _.
Arguments search_order {W T I O E} _.
Arguments queued {W T I O E} _.
Arguments exchange {W T I O E} _.
Arguments drop_old {W T I O E} _.
Arguments notify {W T I O E} _.

Section Requests.
  Context {W I O E : Type} `{Countable Native, Countable T, Countable D}.
  Variable model : thread_model W Native T I D.
  Variable worker : worker_id Native.
  Variable ops : async_model W T I O E.
  Implicit Types (t current : T) (i : I) (w after : W) (err : option E) (next : option O) (key : Z).

  Definition may_request current i key w :=
    attached_thread model worker current i w /\ protected ops i key w.

  Definition target_state i t w :=
    state_interpreter (schedule_of model w) t = Some i.

  (* The old reference is dropped after the slot is replaced and the
     registry lock is released. Its cleanup may replace the slot again. *)
  Definition replace_slot i t next err w after :=
    target_state i t w /\ exists installed cleaned,
      exchange ops t next w installed /\ queued ops installed t = next /\
      (match queued ops w t with
       | None => cleaned = installed
       | Some old => drop_old ops old err installed cleaned
       end) /\ target_state i t cleaned /\ notify ops t cleaned after /\
      queued ops after t = queued ops cleaned t.

  Definition request current i key next err w (hit : bool) after :=
    attached_thread model worker current i after /\
    exists scanned, snapshot ops i key w scanned /\
      match first_target key (search_order ops scanned i) with
      | None => hit = false /\ after = scanned
      | Some t => hit = true /\ replace_slot i t next err scanned after
      end.

  Lemma request_missed current i key next err w after :
    request current i key next err w false after ->
    snapshot ops i key w after /\ first_target key (search_order ops after i) = None.
  Proof.
    intros (_ & scanned & Hscan & Hout).
    destruct (first_target key (search_order ops scanned i)) eqn:Htarget;
      destruct Hout as [Hhit Hout]; first discriminate.
    by subst after.
  Qed.

  Lemma request_matched current i key next err w after :
    request current i key next err w true after ->
    exists scanned t, snapshot ops i key w scanned /\
      first_target key (search_order ops scanned i) = Some t /\ replace_slot i t next err scanned after.
  Proof.
    intros (_ & scanned & Hscan & Hout).
    destruct (first_target key (search_order ops scanned i)) as [t|] eqn:Htarget;
      destruct Hout as [Hhit Hout]; last discriminate.
    by exists scanned, t.
  Qed.

  Lemma previously_empty i t next err w after :
    queued ops w t = None -> replace_slot i t next err w after -> queued ops after t = next.
  Proof.
    intros Hempty (_ & installed & cleaned & _ & Hnew & Hdrop & _ & _ & Hslot).
    rewrite Hempty in Hdrop. by rewrite Hslot Hdrop.
  Qed.

  Lemma changed_during_cleanup i t next err w after :
    replace_slot i t next err w after -> queued ops after t <> next ->
    exists old installed cleaned, queued ops w t = Some old /\
      exchange ops t next w installed /\ queued ops installed t = next /\
      drop_old ops old err installed cleaned /\ queued ops cleaned t <> next.
  Proof.
    intros Hreplace Hchanged. destruct (queued ops w t) as [old|] eqn:Hprior.
    - destruct Hreplace as (_ & installed & cleaned & Hex & Hnew & Hdrop & _ & _ & Hslot).
      rewrite Hprior in Hdrop. rewrite Hslot in Hchanged. by exists old, installed, cleaned.
    - exfalso. apply Hchanged. by eapply previously_empty.
  Qed.
End Requests.
