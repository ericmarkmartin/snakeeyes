From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectRefinement ExceptionFilter
  QuietEffect Text Codecs Modules FrameScopes Evaluation ImportCache ImportExecution ScopedCall.

Record profile (W O E : Type) := {
  filesystem : text -> effect W O E;
  external : effect W O E;
  infer : O * O -> effect W O E;
  clear : E -> W -> W -> Prop;
  release : O -> option E -> W -> W -> Prop
}.
Arguments filesystem {W O E} _.
Arguments external {W O E} _.
Arguments infer {W O E} _.
Arguments clear {W O E} _.
Arguments release {W O E} _.

Section Decode.
  Context {W O E : Type}.
  Variable p : profile W O E.

  Definition decode (path : option text) : effect W (option O) E :=
    match path with
    | Some raw => optional_result (filesystem p raw)
    | None => succeed None
    end.

  Definition attempt cached := scoped (external p) (λ x,infer p (cached,x)) (release p).
  Definition guess cached := suppress (clear p) (attempt cached).

  (* Only inference is best effort. An explicit pathname always
     uses the filesystem decoder and propagates its errors. *)
  Definition source (a : option text * option O) : effect W (option O) E :=
    match a.1,a.2 with None,Some c => guess c | path,_ => decode path end.

  Lemma inferred c s item t :
    source (None,Some c) s (Returned item) t ↔
    match item with
    | Some x => attempt c s (Returned x) t
    | None => ∃ e u,attempt c s (Raised e) u ∧ clear p e u t
    end.
  Proof.
    cbn [source fst snd]. unfold guess. rewrite quiet_iff.
    split; [by intros (v & [= <-] & H);destruct item|].
    intros H. exists item. split; first done. by destruct item.
  Qed.

  Lemma propagates raw cached s e t :
    source (Some raw,cached) s (Raised e) t ↔ filesystem p raw s (Raised e) t.
  Proof.
    cbn [source fst snd decode]. unfold optional_result.
    rewrite chain_raised. split; [intros [H|(x & mid & _ & H & _)];[done|discriminate]|by left].
  Qed.
End Decode.

Section Model.
  Context {W A O P E : Type}.
  Variable m : execution_model W A O P E.
  Local Notation ops := (module_ops (registry m)).

  Definition project : profile W O E := {|
    filesystem := decode_call (codec_ops ops) Filesystem None;
    external := ImportExecution.external m;
    infer := λ a,sourcefile m a.2 a.1;
    clear := FrameScopes.clear (frames (engine m));
    release := release_value ops
  |}.

  Lemma decode_exact path : decode project path = decode_path m path.
  Proof. by destruct path. Qed.

  Theorem source_exact path cached s out t :
    source project (path,cached) s out t ↔ source_path m path cached s out t.
  Proof.
    destruct path,cached; try done. apply quiet_iff.
  Qed.
End Model.

Section Refinement.
  Context {W O E : Type}.
  Variable p q : profile W O E.
  Record compatible := {
    decode_ok : ∀ raw,refines (filesystem p raw) (filesystem q raw);
    external_ok : refines (external p) (external q);
    infer_ok : ∀ a,refines (infer p a) (infer q a);
    clear_ok : ∀ e w t,clear p e w t -> clear q e w t;
    release_ok : subrelease (release p) (release q)
  }.

  Lemma refine_decode path : compatible -> refines (decode p path) (decode q path).
  Proof.
    intros H. destruct path as [raw|]; last apply refines_same.
    apply refines_chain; [apply (decode_ok H)|intros;apply refines_same].
  Qed.

  Theorem refine_source a : compatible -> refines (source p a) (source q a).
  Proof.
    intros H. destruct a as [[raw|] [cached|]]; try by apply refine_decode.
    apply refines_suppress; first apply (clear_ok H).
    apply refines_chain; first apply (external_ok H).
    intros ext. apply refines_cleanup; [apply (release_ok H)|apply (infer_ok H)].
  Qed.
End Refinement.
