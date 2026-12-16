From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Attributes
  Dispatch Methods.

(* A selected function can receive the receiver as its first argument
   without creating a bound object. This rule is for a direct function
   descriptor whose target release leaves the world unchanged.
   The function body itself may mutate the class or raise. *)
Section Selection.
  Context {W Slot E : Type} `{Countable Id}.
  Variable m : method_model W Id Slot E.
  Variable key : list Z.
  Local Notation lookup := (find_special (method_attrs m) key).

  Definition direct_functions :=
    forall w x f, lookup w x = Some f ->
      direct_plan m w f x = Some FunctionDescriptor /\
      forall err mid after, drop_target m (Target f (Some x)) err mid after <-> after = mid.

  Lemma direct_function w x f :
    direct_functions -> lookup w x = Some f ->
    direct_target m f x w = Some (Target f (Some x)).
  Proof.
    intros Hsafe Hf. rewrite /direct_target (proj1 (Hsafe w x f Hf)).
    rewrite /find_special /class_field in Hf.
    by destruct (graph (method_attrs m) w !! x) as [[r|]|].
  Qed.

  Variable missing : Id -> W -> E -> W -> Prop.
  Variable args : list Id.
  Local Notation op := (special_call m key missing args).

  Lemma use_function w x f :
    direct_functions -> lookup w x = Some f ->
    forall out after, op x w out after <-> call_function m f (x :: args) w out after.
  Proof.
    intros Hsafe Hf out after.
    have Hdirect := direct_function _ _ _ Hsafe Hf.
    have Hdrop := proj2 (Hsafe _ _ _ Hf).
    split.
    - intros Hcall. have Hselected := known_slot Hf Hcall.
      apply (direct_call m args f x w _ _ _ Hdirect) in Hselected as (mid & Hbody & Hd).
      by apply Hdrop in Hd as ->.
    - intros Hcall. eapply Dispatch; first exact Hf.
      apply (proj2 (direct_call m args f x w _ _ _ Hdirect)).
      exists after. split; first exact Hcall. by apply Hdrop.
  Qed.

  Lemma absent_function w x :
    lookup w x = None ->
    forall out after, op x w out after <-> reject (missing x) w out after.
  Proof.
    intros Hnone out after. split.
    - intros Hcall. exact (missing_slot Hnone Hcall).
    - intros (e & -> & Hsafe). by eapply Missing.
  Qed.

  Lemma function_at w x f out after :
    direct_functions -> lookup w x = Some f ->
    effect_at (call_function m f (x :: args)) w out after ->
    effect_at (op x) w out after.
  Proof.
    intros Hsafe Hf Hstep r last. rewrite (use_function _ _ _ Hsafe Hf). apply Hstep.
  Qed.
End Selection.
