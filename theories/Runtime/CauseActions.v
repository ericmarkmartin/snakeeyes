From Stdlib Require Import ssreflect Bool List.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Objects ContextEdge ContextActions
  Exception Errors ExceptionFields.
Import ListNotations.

(* The same exchange and release program can focus on the cause slot.
   In this profile callbacks can reenter and clear the cause. They do
   not independently reset the suppression flag. The context is a
   distinct, fixed field and can alias either cause. *)
Section Cause.
  Context `{Countable Id}.
  Variable site : context_site Id.
  Variable hook : Id.
  Variable data : metadata Id.
  Variable context : option Id.
  Local Notation src := (owner site).
  Local Notation slot := (Link Cause).

  Definition publication (ev : event Id) :=
    match ev with Installed _ => true | _ => false end.
  Definition suppress w := hidden data || existsb publication (history w).

  Definition model : field_model (frame Id) Id Id :=
    let base := ContextActions.model site hook data in
    {| view := view base;
       args := args base;
       linked := λ k w _,match k with Cause => current w | ContextLink => context end;
       suppressed := λ w _,suppress w;
       type_name := type_name base;
       is_trace := is_trace base;
       install := λ f e v w t,f = slot ∧ e = src ∧ t = write w v;
       release_field := release_field base;
       bad_trace := bad_trace base |}.

  Lemma identifies w : instance_of (view model) w src = Some src.
  Proof. exact (ContextActions.identifies site hook data w). Qed.

  Lemma publish w v : suppress (write w v) = true.
  Proof. by rewrite /suppress /= existsb_app /= !orb_true_r. Qed.

  Lemma commits w v : commit model slot src v w (write w v).
  Proof.
    split; first by repeat split. split; first done. split; last apply publish.
    by intros [| |[|]].
  Qed.

  Lemma replaces w v rs err : replace model slot src v w err (after site hook w v rs err).
  Proof.
    exists (write w v). split; first apply commits.
    change (clear_effect (released site hook err) (current w)
      (write w v) (after site hook w v rs err)).
    rewrite /after. destruct (current w); last done. apply finish_ok.
  Qed.

  Lemma drop_flag x err w : suppress (release x err w) = suppress w.
  Proof. by rewrite /suppress /= existsb_app /= orb_false_r. Qed.

  Lemma discard_flag v err w : suppress (dispose v err w) = suppress w.
  Proof. destruct v; last done. apply drop_flag. Qed.

  Lemma nested_flag x err w : suppress (nested x err w) = true.
  Proof. by rewrite /nested drop_flag /callback !discard_flag publish. Qed.

  Theorem return_flag w err v t :
    replace model slot src v w err t ->
    suppressed model t src = true ∧ linked model ContextLink t src = context.
  Proof.
    intros (mid & Hcommit & Hrelease). split; last done.
    have Hflag : suppress mid = true := proj2 (proj2 (proj2 Hcommit)).
    change (clear_effect (released site hook err) (current w) mid t) in Hrelease.
    change (suppress t = true). destruct (current w) as [x|]; last by simpl in Hrelease; subst t.
    destruct Hrelease as [->|(_ & _ & _ & _ & ->)].
    - by rewrite drop_flag.
    - apply nested_flag.
  Qed.

  (* The history and the final field need not name the same target.
     The finalizer saw the nonempty published cause and the flag was
     already true then. The nested clear also sets the flag. *)
  Lemma reentered w x y rs err :
    current w = Some x -> fires site hook x (write w (Some y)) rs err = true ->
    let mid := write w (Some y) in
    let t := after site hook w (Some y) rs err in
    suppressed model mid src = true ∧ linked model Cause mid src = Some y ∧
    history t = history w ++ [Installed (Some y); Observed x (Some y) None;
      Installed None; Released y None None; Released y None None; Released x None err] ∧
    linked model Cause t src = None ∧ suppressed model t src = true.
  Proof.
    intros Hx Hfire mid t.
    have Hflag := proj1 (return_flag _ _ _ _ (replaces w (Some y) rs err)).
    split; first apply publish. split; first done. split.
    - rewrite /t /after Hx /finish Hfire /nested /callback /cleared /=.
      by rewrite -!app_assoc.
    - split; last done. exact (nested_result site hook _ _ _ _ _ Hx Hfire).
  Qed.
End Cause.
