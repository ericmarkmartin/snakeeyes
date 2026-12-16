From Stdlib Require Import ssreflect Setoid.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectRefinement OnError OnFailure
  Text Codecs Modules ImportCache ImportExecution ModuleMetadata PathDecode ScopedCall
  ProductDrop ExtendLoan ExtendLaw.

Definition request (O : Type) := (text * O * option text * option text)%type.
Definition saved (O : Type) := (O * option O)%type.
Definition decoded (O : Type) := (O * option O * option O)%type.
Definition raw {O} (a : request O) := a.1.1.1.
Definition code {O} (a : request O) := a.1.1.2.
Definition path {O} (a : request O) := a.1.2.
Definition cached {O} (a : request O) := a.2.
Definition lookup_path {O} (p : request O * saved O) := (path p.1,p.2.2).
Definition pack {O} (p : saved O) (src : option O) : decoded O := (p.1,src,p.2).
Definition args {O} (p : request O * decoded O) : ModuleMetadata.request O :=
  (p.2.1.1,code p.1,p.2.1.2,p.2.2).

Record profile (W O E : Type) := {
  decode_name : text -> effect W O E;
  paths : PathDecode.profile W O E;
  evaluate : ModuleMetadata.request O -> effect W O E
}.
Arguments decode_name {W O E} _.
Arguments paths {W O E} _.
Arguments evaluate {W O E} _.

Section Decode.
  Context {W O E : Type}.
  Variable p : profile W O E.
  Local Notation release := (PathDecode.release (paths p)).

  (* The cache path is acquired before the source path, even though
     source is the earlier argument of the public operation. *)
  Definition partial (a : request O) :=
    extend pair release (decode_name p (raw a)) (λ _,decode (paths p) (cached a)).
  Definition release_partial := combine release (optional release).
  Definition inputs (a : request O) :=
    extend pack release_partial (partial a) (λ b,source (paths p) (lookup_path (a,b))).

  (* Once both path stages have succeeded the order changes. Each
     occurrence is consumed once, including aliased path objects. *)
  Definition release_inputs := combine release_partial (optional release).
  Definition execute (a : request O) :=
    scoped (inputs a) (λ d,evaluate p (args (a,d))) release_inputs.
End Decode.

Section Model.
  Context {W A O P E : Type}.
  Variable m : execution_model W A O P E.
  Local Notation ops := (module_ops (registry m)).
  Local Notation release := (release_value ops).

  Definition project : profile W O E := {|
    decode_name := decode_call (codec_ops ops) UTF8 None;
    paths := PathDecode.project m;
    evaluate := ModuleMetadata.execute (ModuleMetadata.project m)
  |}.

  Lemma inputs_exact name co src cp s out t :
    inputs project (name,co,src,cp) s out t ↔ decode_inputs m name src cp s out t.
  Proof.
    unfold inputs,partial,decode_inputs. unfold extend at 1. rewrite continue_extend.
    apply chain_iff; first done. intros n u r v.
    apply chain_iff.
    - intros w y z. apply release_after_failure. by rewrite -decode_exact.
    - intros c w y z. apply chain_iff; last done.
      intros a b d. exact (release_after_failure _ _ (release_partial project) (n,c)
        a b d (source_exact m src c)).
  Qed.

  Theorem execute_exact name co src cp s out t :
    execute project (name,co,src,cp) s out t ↔ exec_bytes m name co src cp s out t.
  Proof.
    apply chain_iff; first apply inputs_exact.
    intros [[n path] cached] w y z. unfold release_inputs,release_partial.
    rewrite cleanup_both. unfold cleanup at 1 3.
    f_equiv. intros u. rewrite cleanup_both.
    cbn [args code fst snd project evaluate]. by rewrite ModuleMetadata.execute_exact.
  Qed.
End Model.

Section Refinement.
  Context {W O E : Type}.
  Variable p q : profile W O E.
  Record compatible := {
    name_ok : ∀ raw,refines (decode_name p raw) (decode_name q raw);
    paths_ok : PathDecode.compatible (paths p) (paths q);
    evaluate_ok : ∀ args,refines (evaluate p args) (evaluate q args)
  }.

  Theorem refine a : compatible -> refines (execute p a) (execute q a).
  Proof.
    intros H. have Hd := release_ok _ _ (paths_ok H).
    have Hopt := sub_optional _ _ Hd.
    have Hpair := sub_pair _ _ _ _ Hd Hopt.
    apply refines_chain.
    - apply refines_extend; first done.
      + apply refines_extend; [done|apply (name_ok H)|].
        intros n. apply refine_decode,(paths_ok H).
      + intros b. apply refine_source,(paths_ok H).
    - intros d. apply refines_cleanup; [by apply sub_pair|apply (evaluate_ok H)].
  Qed.
End Refinement.
