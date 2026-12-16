From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects ExceptionFilter Interop CallStack Participants.

(* Resolve both functions before invoking the primary. Only a matched
   exception with a saved fallback is cleared. The fallback receives
   the original arguments after cleanup and its outcome is final. *)
Inductive fallback_code (L Id E : Type) :=
  | CapturePair (key : L) (raw : list Id)
  | InspectReply (saved : option (Id * list Id)) (out : api_result Id E)
  | InvokeSaved (f : Id) (raw : list Id).
Arguments CapturePair {L Id E} _ _.
Arguments InspectReply {L Id E} _ _.
Arguments InvokeSaved {L Id E} _ _.

Definition backup_slot {Id} (backup : option Id) (raw : list Id) :=
  match backup with Some d => Some (d,raw) | None => None end.

Definition retry_target {Id E} (matches : E -> bool) (saved : option (Id * list Id))
    (reply : api_result Id E) :=
  match saved, reply with
  | Some target, Raised e => if matches e then Some (target,e) else None
  | _, _ => None
  end.

Section Service.
  Context {W L Id E : Type}.
  Variable choose : W -> L -> list Id -> Id * option Id.
  Variable matches : E -> bool.
  Variable clear : E -> W -> W -> Prop.
  Local Notation slot := (option (Id * list Id)).
  Local Notation code := (fallback_code L Id E).
  Local Notation signal := (command Id E code slot).

  Inductive fallback_step : code -> W * option E -> signal -> W -> Prop :=
    | CaptureStep w key raw :
        fallback_step (CapturePair key raw) (w,None)
          (Request (choose w key raw).1 raw (backup_slot (choose w key raw).2 raw)) w
    | DeliverStep w saved reply :
        retry_target matches saved reply = None ->
        fallback_step (InspectReply saved reply) (w,pending reply) (Respond reply) w
    | DiscardStep w saved reply g raw e after :
        retry_target matches saved reply = Some ((g,raw),e) ->
        clear e w after ->
        fallback_step (InspectReply saved reply) (w,pending reply)
          (Continue (InvokeSaved g raw) None) after
    | BackupStep w g raw :
        fallback_step (InvokeSaved g raw) (w,None) (Request g raw None) w.

  Definition fallback_service : participant W Id E L code slot :=
    Participant (λ key _, CapturePair key) fallback_step InspectReply.

  Variable calls : positional W Id E.

  Definition finish_pair saved reply : effect W Id E :=
    match retry_target matches saved reply with
    | None => λ w r t, r = reply ∧ t = w
    | Some ((g,raw),e) => λ w r t, ∃ u, clear e w u ∧ calls g raw u r t
    end.

  Definition fallback_action key raw : effect W Id E :=
    λ w r t, let pair := choose w key raw in
      ∃ reply mid, calls pair.1 raw w reply mid ∧
        finish_pair (backup_slot pair.2 raw) reply mid r t.

  (* Expose the same exception filter used by optional runtime lookup.
     This law is relational even when cleanup changes the world. *)
  Theorem filter_fallback key raw w f g r t :
    choose w key raw = (f,Some g) ->
    fallback_action key raw w r t <->
    chain (catch_missing matches clear (calls f raw))
      (λ hit, match hit with Some x => succeed x | None => calls g raw end) w r t.
  Proof.
    intros H. unfold fallback_action. rewrite H. cbn [fst snd]. split.
    - intros ([x|e] & mid & Hrun & Hrest).
      + exists (Returned (Some x)),mid. split; [by apply capture_found|exact Hrest].
      + unfold finish_pair in Hrest. cbn [retry_target backup_slot] in Hrest.
        destruct (matches e) eqn:He.
        * destruct Hrest as (u & Hclear & Hnext). exists (Returned None),u. split; last done.
          apply capture_absent. by exists e,mid.
        * exists (Raised e),mid. split; [by apply capture_error|exact Hrest].
    - intros ([[x|]|e] & mid & Hrun & Hrest).
      + apply capture_found in Hrun. by exists (Returned x),mid.
      + apply capture_absent in Hrun as (e & u & He & Hmatch & Hclear).
        exists (Raised e),u. split; first done. unfold finish_pair.
        cbn [retry_target backup_slot]. rewrite Hmatch. by exists mid.
      + apply capture_error in Hrun as [He Hmatch]. exists (Raised e),mid. split; first done.
        unfold finish_pair. cbn [retry_target backup_slot]. by rewrite Hmatch.
  Qed.

  Lemma no_backup key raw w f r t :
    choose w key raw = (f,None) ->
    fallback_action key raw w r t <-> calls f raw w r t.
  Proof.
    intros H. rewrite /fallback_action H. split.
    - by intros (out & u & Hrun & -> & ->).
    - intros Hrun. by exists r,t.
  Qed.
End Service.
