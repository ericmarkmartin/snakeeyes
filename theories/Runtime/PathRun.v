From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram
  PathConversion PathDispatch PathEncoding PathLookup PathGraph PathCodec.

(* Executable decisions for this finite graph. The correctness theorems
   characterize all allowed outcomes of the existing relational APIs. *)
Local Notation operation := (program scene nat nat).
Definition complain why old : operation := EffectProgram.fail (report why old).
Definition verify (test : scene -> nat -> bool) why y : operation :=
  λ w, if test w y then ret y w else cleanup_with free y (complain why None) w.
Definition method f : operation :=
  bind (cleanup_with free f (body f)) (verify (supported model) InvalidResult).
Definition find x w :=
  match PathGraph.resolve w x with Some d => fetch d w | None => (Returned None,w) end.
Definition special x w :=
  match find x w with
  | (Returned (Some f),mid) => method f mid
  | (Returned None,mid) => complain MissingMethod None mid
  | (Raised e,mid) => complain MissingMethod (Some e) mid
  end.
Definition resolver x : operation :=
  λ w, if supported model w x then ret x w else special x w.

Lemma complaint why old : implements (reject model why old) (complain why old).
Proof. apply (fail_ok (report why old)). Qed.

Lemma verified test why y : implements (check_value model test why y) (verify test why y).
Proof.
  intros w out after. rewrite /check_value /verify. destruct (test w y); first done.
  rewrite -rejected.
  exact (cleanup_ok free y _ _ (complaint why None) w out after).
Qed.

Lemma method_exact f : implements (checked_call model f) (method f).
Proof.
  apply bind_ok.
  - exact (cleanup_ok free f _ _ (related_ok (body f))).
  - intros. apply verified.
Qed.

Lemma find_exact x : implements (PathConversion.special model x) (find x).
Proof.
  intros w out after.
  change (lookup_path attrs absent x w out after <->
    out = (find x w).1 /\ after = (find x w).2).
  rewrite /lookup_path /find /PathGraph.resolve.
  destruct (Methods.find_special attrs path_name w x) as [d|]; last done.
  apply fetch_exact.
Qed.

Lemma special_exact x : implements (dispatch model x) (special x).
Proof.
  intros w out after. rewrite /dispatch /special.
  have Hfind := find_exact x w.
  destruct (find x w) as [found mid]. cbn [fst snd] in Hfind.
  have Hnext : ∀ answer last, PathConversion.special model x w answer last <->
    answer = found /\ last = mid by apply Hfind.
  split.
  - intros (answer & last & Hget & Hstep). apply Hnext in Hget as [-> ->].
    destruct found as [[f|]|e]; [by apply method_exact|by apply complaint|by apply complaint].
  - intros Hstep. exists found,mid. split; first by apply Hnext.
    destruct found as [[f|]|e]; [by apply method_exact|by apply complaint|by apply complaint].
Qed.

Theorem resolve_exact x : implements (PathConversion.resolve model x) (resolver x).
Proof.
  intros w out after. rewrite -dispatch_exact /resolver.
  destruct (supported model w x); first done. apply special_exact.
Qed.

Definition inspect kind := verify (zero_free model) (EmbeddedNUL kind).
Definition exchange_path kind path data : operation :=
  bind (cleanup_with free path (work kind data)) (inspect kind).
Definition finish kind path : operation := λ w,
  match view model w path with
  | None => complain InvalidResult None w
  | Some (source,data) =>
      if same_kind source kind then inspect kind path w else exchange_path kind path data w
  end.
Definition execute kind x := bind (resolver x) (finish kind).

Lemma exchange_at kind path source data w :
  source <> kind -> view model w path = Some (source,data) ->
  effect_at (exchange model kind path data) w
    (exchange_path kind path data w).1 (exchange_path kind path data w).2.
Proof.
  intros Hd Hv.
  have Hwork := work_exact kind path source data w Hd Hv.
  have Hcleanup := cleanup_at _ (released free) path w _ _
    (free path (Effects.pending (work kind data w).1) (work kind data w).2)
    Hwork ltac:(by intros).
  rewrite /exchange /exchange_path /bind /cleanup_with.
  destruct (work kind data w) as [[y|e] mid]; cbn [fst snd] in *.
  - exact (chain_success_at _ _ _ _ _ _ _ Hcleanup
      (verified (zero_free model) (EmbeddedNUL kind) y _)).
  - exact (chain_error_at _ _ _ _ _ Hcleanup).
Qed.

Lemma finish_at kind path source data w :
  view model w path = Some (source,data) ->
  effect_at (make_path model kind path) w (finish kind path w).1 (finish kind path w).2.
Proof.
  intros Hv out after.
  rewrite -(choose_path model kind path source data w out after (authorized kind) Hv) /finish Hv.
  destruct (same_kind source kind) eqn:Hsame; first by apply verified.
  apply (exchange_at kind path source data w); last done.
  by intros ->; destruct kind.
Qed.

Theorem convert_exact kind x : implements (convert model kind x) (execute kind x).
Proof.
  intros w. rewrite /execute /bind. have Hresolve := resolve_exact x w.
  destruct (resolver x w) as [[path|e] mid]; cbn [fst snd] in Hresolve.
  - have Hpath : PathConversion.resolve model x w (Returned path) mid by apply Hresolve.
    destruct (resolved _ _ _ _ _ Hpath) as (source & data & Hv).
    exact (chain_success_at (PathConversion.resolve model x) (make_path model kind)
      _ _ _ _ _ Hresolve (finish_at kind path source data mid Hv)).
  - exact (chain_error_at (PathConversion.resolve model x) (make_path model kind) _ _ _ Hresolve).
Qed.
