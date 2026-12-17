From Stdlib Require Import List PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Text FrameScopes Evaluation
  Compilation CompilerStages CompilerModes EffectProjection CompilerProjection EvalBuiltins EvalProgram
  ExpressionSurface.
Require SnakeEyes.Runtime.CompilerScene SnakeEyes.Runtime.CompilerFixture SnakeEyes.Runtime.EvalScene.
Import ListNotations.

(* Each fixture runs once. The compiler observes its own state and
   records every drop. The evaluator can see changes made by the
   compiler's audit hook. A caller can retain the code either directly
   or through a traceback after both temporaries have been released. *)
Record state := State {
  compiler_state : CompilerScene.scene;
  frame_state : EvalScene.scene;
  inject : bool;
  retained : option CompilerScene.artifact
}.

Definition compile_part {A} (f : CompilerScene.scene -> A * CompilerScene.scene) s :=
  let x := f (compiler_state s) in
    (x.1,State x.2 (frame_state s) (inject s) (retained s)).
Definition eval_part {A} (f : EvalScene.scene -> A * EvalScene.scene) s :=
  let x := f (frame_state s) in
    (x.1,State (compiler_state s) x.2 (inject s) (retained s)).

Definition install s :=
  if inject s then
    let e := frame_state s in
    EvalScene.Scene EvalScene.SuppliedModule EvalScene.Imported true
      (EvalScene.selection e) (EvalScene.history e ++ [EvalScene.Install])
  else frame_state s.
Definition audit a s :=
  let reply := CompilerScene.audit a (compiler_state s) in
  (reply.1,State reply.2 (install s) (inject s) (retained s)).

(* A drop of the compiler's temporary code leaves the saved occurrence
   in place. A subsequent caller drop or dismissal of the exception
   ends the separate retention. *)
Definition keep_after x s :=
  if Nat.eqb x EvalScene.body_error then None else
  if Nat.eqb x CompilerScene.code_id then
    match CompilerScene.issued (compiler_state s) with None => None | Some _ => retained s end
  else retained s.
Definition release x err s :=
  State (CompilerScene.remove x err (compiler_state s))
    (if Nat.eqb x EvalScene.function_id then EvalScene.drop x err (frame_state s) else frame_state s)
    (inject s) (keep_after x s).

Definition compiler_ops : CompilerModes.callbacks state nat text := {|
  file := λ raw,compile_part (CompilerScene.read raw);
  drop := release;
  allocate := compile_part CompilerScene.reserve;
  CompilerModes.free := λ _ err s,
    State (CompilerScene.log (compiler_state s) (CompilerScene.FreeArena err))
    (frame_state s) (inject s) (retained s);
  notify := audit;
  parse := λ k a,compile_part (CompilerScene.analyze k a);
  emit := λ k a,compile_part (CompilerScene.generate k a.2);
  invalid := compile_part (CompilerModes.invalid CompilerScene.services);
  unsupported := λ a,compile_part (CompilerModes.unsupported CompilerScene.services a)
|}.

Lemma projects kind :
  CompilerProjection.projection compiler_state
    (CompilerModes.select compiler_ops kind)
    (CompilerModes.select CompilerScene.services kind).
Proof.
  destruct kind as [[]|]; constructor; by intros.
Qed.

Definition names : EvalBuiltins.callbacks state nat := {|
  lookup := λ g,eval_part (EvalScene.resolve g);
  fallback := λ _,EvalScene.ambient;
  EvalBuiltins.dictionary := λ s,EvalScene.project (frame_state s)
|}.
Definition captured reply s :=
  let keep := match reply with
    | Returned x => Nat.eqb x CompilerScene.code_id
    | Raised e => Nat.eqb e EvalScene.body_error
    end in
  if keep then CompilerScene.issued (compiler_state s) else None.
Definition evicted s :=
  let e := frame_state s in
  if inject s then EvalScene.Scene (EvalScene.request e) EvalScene.Absent
    (EvalScene.redirected e) (EvalScene.selection e) (EvalScene.history e)
  else e.
Definition dispatch arg s :=
  let reply := EvalScene.execute arg (evicted s) in
  (reply.1,State (compiler_state s)
     (if inject s then EvalScene.log reply.2 EvalScene.Evict else reply.2)
     (inject s) (captured reply.1 s)).

(* The body reads the captured dictionary independently of the globals
   entry just removed. All service outputs still lie in the old pool. *)
Lemma dispatch_result arg s :
  (dispatch arg s).1 = (EvalScene.execute arg (frame_state s)).1.
Proof. destruct s as [c [k b r m es] [] saved]; destruct k; done. Qed.

Definition evaluator_ops : EvalProgram.callbacks state bool nat := {|
  EvalProgram.names := names;
  build := λ d,eval_part (EvalScene.make d);
  prepare := λ args,eval_part (EvalScene.enter args);
  EvalProgram.dispatch := dispatch;
  EvalProgram.release := release
|}.

Definition artifact s x :=
  match CompilerFixture.stored (compiler_state s) x with
  | Some d => Some d
  | None => if Nat.eqb x CompilerScene.code_id then retained s else None
  end.
Definition chars s := CompilerFixture.chars (compiler_state s).
Definition filename s x := option_map CompilerScene.spelling (artifact s x).
Definition layout s x := option_map (λ _,Shape 0 0) (artifact s x).
Definition services := Services compiler_ops evaluator_ops layout
  (λ s,EvalScene.dictionary (frame_state s)) (λ s,EvalScene.mapping (frame_state s)) chars filename id.

Lemma prepared a s : ExpressionSurface.prepared services a EvalScene.global_id s.
Proof. intros co t _. by split; last left. Qed.

Section Surface.
  Variable sc : scopes state bool nat nat.
  Local Notation m := (ExpressionSurface.model services sc).

  Lemma matches : ExpressionSurface.matches services sc.
  Proof.
    constructor; [|done|done|done]. intros raw s path t H.
    have Hread : CompilerScene.read raw (compiler_state s) = (Returned path,compiler_state t).
    { exact (observed _ _ _ _ _ _ (CompilerProjection.path _ _ _ (projects (Some Expression)) raw) H). }
    apply CompilerFixture.read_name in Hread as (value & -> & Hv & Hmem).
    exists value. split; [exact Hmem|exact (CompilerScene.decoded_valid _ _ Hv)].
  Qed.

  Lemma fields u path co t :
    CompilerFixture.metadata (compiler_state u) path co (compiler_state t) ->
    CompilerStages.certificate m u path co t.
  Proof.
    intros [Hshape (value & Hview & Hfilename)].
    change (layout t co = Some (Shape 0 0) ∧ ∃ value,
      (chars u path = Some value ∧ valid_text value) ∧ filename t co = Some value).
    unfold layout,filename,artifact.
    unfold CompilerFixture.name,CompilerFixture.layout in *.
    destruct (CompilerFixture.stored (compiler_state t) co); last discriminate.
    split; first done. by exists value.
  Qed.

  Theorem certified : ExpressionSurface.certified services sc.
  Proof.
    intros k Hk.
    exact (CompilerProjection.certificate _ _ _ (projects (Some k)) _ _
      (CompilerFixture.certified_metadata k Hk) fields).
  Qed.
End Surface.
