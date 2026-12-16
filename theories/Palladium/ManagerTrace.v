From Stdlib Require Import ssreflect.
From stdpp Require Import countable.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ContextManager.

(* Exact prefix rules follow a particular world through lookup,
   release and each call. They make no determinacy assumption about
   other worlds. The saved exit is fixed before entering the body. *)
Section Prefix.
  Context {W Slot A E : Type} `{Countable Id}.
  Variable model : context_model W Id Slot E.
  Variable x : Id.
  Local Notation bind := (bind_method model).
  Local Notation capture_x := (capture model x).
  Local Notation enter := (enter_context model x).

  Lemma capture_at f g w first mid ready :
    effect_at (bind EnterMethod x) w (Returned f) first ->
    effect_at (bind ExitMethod x) first (Returned g) mid ->
    (∀ u, drop_temporary model x None mid u <-> u = ready) ->
    effect_at capture_x w (Returned (f,g)) ready.
  Proof.
    intros Ha Hb Hd out u. split.
    - intros Hcap. destruct Hcap as [e m v H1 H2 | a m e n z v H1 H2 H3 H4 |
        a b m n v H1 H2 H3].
      + apply Ha in H1. naive_solver.
      + apply Ha in H1 as [[= ->] ->]. apply Hb in H2. naive_solver.
      + apply Ha in H1 as [[= ->] ->]. apply Hb in H2 as [[= ->] ->].
        split; first done. by apply Hd.
    - intros [-> ->]. eapply (Captured _ _ _ _ _ first mid).
      + by apply Ha.
      + by apply Hb.
      + by apply Hd.
  Qed.

  Lemma enter_success_at f g w ready value final :
    effect_at capture_x w (Returned (f,g)) ready ->
    effect_at (invoke_enter model f) ready (Returned value) final ->
    effect_at enter w (Returned (g,value)) final.
  Proof.
    intros Hcapture Hcall out u. split.
    - intros Henter. destruct Henter as [e v Hcap | a b m e n v Hcap H1 H2 |
        a b m y v Hcap H1].
      + apply Hcapture in Hcap. naive_solver.
      + apply Hcapture in Hcap as [[= -> ->] ->]. apply Hcall in H1. naive_solver.
      + apply Hcapture in Hcap as [[= -> ->] ->]. apply Hcall in H1 as [[= ->] ->]. done.
    - intros [-> ->]. eapply (Entered _ _ _ f g ready); [by apply Hcapture|by apply Hcall].
  Qed.

  Lemma enter_error_at f g w ready e mid final :
    effect_at capture_x w (Returned (f,g)) ready ->
    effect_at (invoke_enter model f) ready (Raised e) mid ->
    (∀ u, drop_temporary model g (Some e) mid u <-> u = final) ->
    effect_at enter w (Raised e) final.
  Proof.
    intros Hcapture Hcall Hd out u. split.
    - intros Henter. destruct Henter as [err v Hcap | a b m err n v Hcap H1 H2 |
        a b m y v Hcap H1].
      + apply Hcapture in Hcap. naive_solver.
      + apply Hcapture in Hcap as [[= -> ->] ->]. apply Hcall in H1 as [[= ->] ->].
        split; first done. by apply Hd.
      + apply Hcapture in Hcap as [[= -> ->] ->]. apply Hcall in H1. naive_solver.
    - intros [-> ->]. eapply (EnterFailed _ _ _ f g ready e mid).
      + by apply Hcapture.
      + by apply Hcall.
      + by apply Hd.
  Qed.

  Variable body : Id -> effect W A E.
  Local Notation program := (with_context model body x).

  Lemma setup_error_at w e u :
    effect_at enter w (Raised e) u -> effect_at program w (Raised e) u.
  Proof.
    intros He out t. split.
    - intros Hrun. destruct Hrun as [err v Hentry|g y v r z result after Hentry Hb Hx].
      + apply He in Hentry as [[= ->] ->]. done.
      + apply He in Hentry. naive_solver.
    - intros [-> ->]. constructor. by apply He.
  Qed.

  Lemma block_at w g y entered reason mid :
    effect_at enter w (Returned (g,y)) entered ->
    effect_at (body y) entered reason mid ->
    ∀ out u, program w out u <-> leave_context model g reason mid out u.
  Proof.
    intros He Hb out u. split.
    - intros Hrun. destruct Hrun as [err v Hentry|saved value v r z result after Hentry Hbody Hx].
      + apply He in Hentry. naive_solver.
      + apply He in Hentry as [[= -> ->] ->]. apply Hb in Hbody as [-> ->]. done.
    - intros Hleave. eapply (RunBody _ _ _ _ g y entered reason mid).
      + by apply He.
      + by apply Hb.
      + done.
  Qed.

  Lemma leaving_at (reason : api_result A E) saved w reply mid :
    effect_at (invoke_exit model saved (exit_args model w reason)) w reply mid ->
    ∀ out u, leave_context model saved reason w out u <->
      finish_exit model saved reason reply mid out u.
  Proof.
    intros Hcall out u. split.
    - intros (r & v & Hrun & Hfinish). by apply Hcall in Hrun as [-> ->].
    - intros Hfinish. exists reply,mid. split; [by apply Hcall|done].
  Qed.
End Prefix.
