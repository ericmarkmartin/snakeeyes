From Stdlib Require Import ssreflect Setoid.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectRefinement EffectProgram
  Text Codecs FrameScopes Evaluation Compilation CompilerStages CompilerProgram
  CompilerModes CompilerAgreement.
Require SnakeEyes.Runtime.CacheSurface.

(* A deterministic instance of the public compiler. Ancillary codec
   operations have no transitions in this profile. The syntax token
   supplies any source bytes used by the code generator. *)
Section Surface.
  Context {S A Id T : Type}.
  Variable c : CompilerModes.callbacks S Id T.
  Variable ev : evaluator S A Id Id.
  Variable chars name : S -> Id -> option text.
  Variable source_of : T -> text.

  Definition filesystem : codec_model S Id Id :=
    CacheSurface.codecs_for chars (λ _ _ _,False)
      (λ scheme errors raw,match scheme,errors with
       | Filesystem,None => related (file c raw)
       | _,_ => λ _ _ _,False
       end).
  Definition model : compiler S A Id Id T := {|
    evaluator_model := ev;
    codecs := filesystem;
    bad_start := reported (invalid c);
    arena := related (allocate c);
    free_arena := released (free c);
    audit := λ raw path,related (notify c (raw,path));
    Compilation.parse := λ raw path k,related (parse c k (raw,path));
    Compilation.emit := λ tree path k,related (emit c k ((source_of tree,path),tree));
    unsupported_signature := λ tree path,
      reported (unsupported c ((source_of tree,path),tree));
    code_filename := name
  |}.

  Local Notation p k := (CompilerProgram.public (CompilerModes.select c (Some k))).
  Local Notation q k := (CompilerStages.project model k).
  Local Notation view := (string_view (strings filesystem)).

  Record matches := {
    valid_name : ∀ raw s path t,file c raw s = (Returned path,t) -> ∃ value,view t path value;
    release_ok : FrameScopes.release (frames ev) = released (drop c);
    source_ok : ∀ k raw path tree,
      emit c k ((raw,path),tree) = emit c k ((source_of tree,path),tree);
    signature_ok : ∀ raw path tree,
      unsupported c ((raw,path),tree) = unsupported c ((source_of tree,path),tree)
  }.

  Variable H : matches.

  Lemma read_exact raw s out t :
    decode_call filesystem Filesystem None raw s out t ↔ related (file c raw) s out t.
  Proof.
    split; first by intros [Hread _].
    intros Hread. split; first done. destruct out as [path|e]; last done.
    have Hr : file c raw s = (Returned path,t).
    { destruct Hread as [Hx Ht]. rewrite Hx Ht. apply surjective_pairing. }
    destruct (valid_name H _ _ _ _ Hr) as (value & Hvalue).
    exists value. split; first done. done.
  Qed.

  Lemma emit_exact k a tree s out t :
    write_code (p k) a tree s out t ↔ write_code (q k) a tree s out t.
  Proof.
    destruct a as [raw path]. destruct k.
    - change (related (emit c Interactive ((raw,path),tree)) s out t ↔
        related (emit c Interactive ((source_of tree,path),tree)) s out t).
      by rewrite (source_ok H).
    - change (related (emit c ModuleInput ((raw,path),tree)) s out t ↔
        related (emit c ModuleInput ((source_of tree,path),tree)) s out t).
      by rewrite (source_ok H).
    - change (related (emit c Expression ((raw,path),tree)) s out t ↔
        related (emit c Expression ((source_of tree,path),tree)) s out t).
      by rewrite (source_ok H).
    - change (related (fail (unsupported c ((raw,path),tree))) s out t ↔
        reject (reported (unsupported c ((source_of tree,path),tree))) s out t).
      rewrite (signature_ok H). symmetry. apply fail_ok.
  Qed.

  Lemma forward k : compatible (p k) (q k).
  Proof.
    constructor.
    - intros raw s out t. apply read_exact.
    - intros x err s t. change (released (drop c) x err s t -> FrameScopes.release (frames ev) x err s t).
      by rewrite (release_ok H).
    - by intros s out t.
    - by intros x err s t.
    - by intros [raw path] s out t.
    - by intros [raw path] s out t.
    - intros a tree s out t. apply emit_exact.
  Qed.

  Lemma backward k : compatible (q k) (p k).
  Proof.
    constructor.
    - intros raw s out t. apply read_exact.
    - intros x err s t. change (FrameScopes.release (frames ev) x err s t -> released (drop c) x err s t).
      by rewrite (release_ok H).
    - by intros s out t.
    - by intros x err s t.
    - by intros [raw path] s out t.
    - by intros [raw path] s out t.
    - intros a tree s out t. apply emit_exact.
  Qed.

  Definition certified :=
    ∀ k,k ≠ Signature -> fields (p k) (CompilerStages.certificate model).

  Lemma agreement : certified -> stages c model.
  Proof.
    intros Hfields. constructor; [apply forward|exact Hfields|by intros].
  Qed.

  (* The ordinary API also admits no extra executions for this surface.
     Its filename and arena cleanups are the same services, even for
     the start values that bypass allocation. *)
  Lemma reflect kind a :
    refines (Compilation.compile model a.1 a.2 kind) (CompilerModes.public c kind a).
  Proof.
    intros s out t (first & u & Hread & Hrest).
    exists first,u. split; first by apply (proj1 (read_exact _ _ _ _)).
    destruct first as [path|e]; last done.
    destruct Hrest as [Hrun _]. destruct kind as [k|].
    - exact (refine_file _ _ (backward k) a.1 path u out t Hrun).
    - destruct Hrun as (v & (e & -> & He & Hv) & Hdrop).
      exists v. split.
      + exists (Raised e),v. split; last done. by rewrite He Hv.
      + change (FrameScopes.release (frames ev) path (Some e) v t) in Hdrop.
        by rewrite (release_ok H) in Hdrop.
  Qed.

  Theorem exact kind a :
    certified -> implements (Compilation.compile model a.1 a.2 kind) (CompilerModes.run c kind a).
  Proof.
    intros Hfields s out t. split.
    - intros Hrun. exact (proj1 (CompilerProgram.run_ok _ a s out t)
        (reflect _ _ _ _ _ Hrun)).
    - intros Hout. apply (CompilerAgreement.specialize c model kind a (agreement Hfields)).
      by apply (proj2 (CompilerProgram.run_ok _ a s out t)).
  Qed.
End Surface.
