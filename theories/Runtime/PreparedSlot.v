From Stdlib Require Import ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Dispatch.

(* Some C APIs first inspect a slot, initialize the type only on a
   miss, and then read the slot exactly once more. The outer operation
   is itself an ordinary slot_call with a preparation branch. *)
Inductive prepared_slot (S : Type) := Existing (slot : S) | Initialize.
Arguments Existing {S} _.
Arguments Initialize {S}.

Section Prepared.
  Context {W O S A E : Type}.
  Variable lookup : W -> O -> option S.
  Variable ready : W -> O -> bool.
  Variable prepare : O -> effect W unit E.
  Variable missing : O -> W -> E -> W -> Prop.
  Variable invoke : S -> O -> effect W A E.

  Definition resolve w x :=
    match lookup w x with
    | Some s => Some (Existing s)
    | None => if ready w x then None else Some Initialize
    end.

  Definition prepared_handler choice x :=
    match choice with
    | Existing s => invoke s x
    | Initialize => chain (prepare x) (fun _ => slot_call lookup missing invoke x)
    end.

  Definition prepared_call := slot_call resolve missing prepared_handler.

  Lemma found w x s : resolve w x = Some (Existing s) <-> lookup w x = Some s.
  Proof.
    unfold resolve. destruct (lookup w x), (ready w x); split; try discriminate; congruence.
  Qed.

  Lemma absent w x :
    resolve w x = None <-> lookup w x = None /\ ready w x = true.
  Proof.
    clear prepare missing invoke. unfold resolve. destruct (lookup w x), (ready w x); intuition discriminate.
  Qed.

  Lemma unready w x :
    resolve w x = Some Initialize <-> lookup w x = None /\ ready w x = false.
  Proof.
    clear prepare missing invoke. unfold resolve. destruct (lookup w x), (ready w x); intuition discriminate.
  Qed.

  Lemma prepared_existing x w s out after :
    lookup w x = Some s -> prepared_call x w out after <-> invoke s x w out after.
  Proof.
    intros Hslot. apply found in Hslot. split.
    - intros Hrun. exact (known_slot Hslot Hrun).
    - intros Hrun. eapply Dispatch; [exact Hslot|exact Hrun].
  Qed.

  Lemma prepared_absent x w out after :
    lookup w x = None -> ready w x = true ->
    prepared_call x w out after <-> reject (missing x) w out after.
  Proof.
    intros Hslot Hready. assert (Hnone : resolve w x = None) by (apply absent; done).
    split.
    - intros Hrun. exact (missing_slot Hnone Hrun).
    - intros (e & -> & Hmissing). by apply Missing.
  Qed.

  Lemma prepare_once x w out after :
    lookup w x = None -> ready w x = false ->
    prepared_call x w out after <->
    chain (prepare x) (fun _ => slot_call lookup missing invoke x) w out after.
  Proof.
    intros Hslot Hready.
    assert (Hinit : resolve w x = Some Initialize) by (apply unready; done).
    split.
    - intros Hrun. exact (known_slot Hinit Hrun).
    - intros Hrun. eapply Dispatch; [exact Hinit|exact Hrun].
  Qed.

  Lemma prepared_fails x w e mid :
    lookup w x = None -> ready w x = false ->
    effect_at (prepare x) w (Raised e) mid ->
    effect_at (prepared_call x) w (Raised e) mid.
  Proof.
    intros Hslot Hready Hprep out after. rewrite (prepare_once _ _ _ _ Hslot Hready).
    by apply chain_error_at.
  Qed.

  Lemma prepared_installs x w mid s out after :
    lookup w x = None -> ready w x = false ->
    effect_at (prepare x) w (Returned tt) mid -> lookup mid x = Some s ->
    prepared_call x w out after <-> invoke s x mid out after.
  Proof.
    intros Hslot Hready Hprep Hfound.
    rewrite (prepare_once _ _ _ _ Hslot Hready) (chain_at _ _ _ _ _ Hprep).
    split.
    - intros Hrun. exact (known_slot Hfound Hrun).
    - intros Hrun. eapply Dispatch; [exact Hfound|exact Hrun].
  Qed.
End Prepared.
