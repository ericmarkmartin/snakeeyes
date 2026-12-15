From Stdlib Require Import ZArith ssreflect.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs FrameScopes Evaluation.

Inductive start := Interactive | ModuleInput | Expression | Signature.

(* Parsing and code generation are effects. A runtime can supply them
   without adopting a source semantics. T denotes an internal syntax tree. *)
Record compiler (W A O E T : Type) := {
  evaluator_model : evaluator W A O E;
  codecs : codec_model W O E;
  bad_start : W -> E -> W -> Prop;
  arena : effect W unit E;
  free_arena : unit -> option E -> W -> W -> Prop;
  audit : text -> O -> effect W unit E;
  parse : text -> O -> start -> effect W T E;
  emit : T -> O -> start -> effect W O E;
  unsupported_signature : T -> O -> W -> E -> W -> Prop;
  code_filename : W -> O -> option text
}.
Arguments evaluator_model {W A O E T} _.
Arguments codecs {W A O E T} _.
Arguments bad_start {W A O E T} _.
Arguments arena {W A O E T} _.
Arguments free_arena {W A O E T} _.
Arguments audit {W A O E T} _.
Arguments parse {W A O E T} _.
Arguments emit {W A O E T} _.
Arguments unsupported_signature {W A O E T} _.
Arguments code_filename {W A O E T} _.

Section Compilation.
  Context {W A O E T : Type}.
  Variable m : compiler W A O E T.
  Let ev := evaluator_model m.
  Local Notation drop := (release (frames ev)).

  Definition generate path mode tree : effect W O E :=
    match mode with
    | Signature => reject (unsupported_signature m tree path)
    | _ => emit m tree path mode
    end.

  (* CPython checks the start symbol after decoding the filename.
     Entering the parser triggers the compile audit event. *)
  Definition compile_object source path mode : effect W O E :=
    match mode with
    | None => reject (bad_start m)
    | Some start =>
        chain (arena m) (fun ticket => cleanup (free_arena m) ticket
          (chain (audit m source path) (fun _ =>
            chain (parse m source path start) (generate path start))))
    end.

  Definition compile source filename mode : effect W O E :=
    chain (decode_call (codecs m) Filesystem None filename) (fun path w out after =>
      cleanup drop path (compile_object source path mode) w out after /\
      match out with
      | Returned co =>
          code_shape ev after co = Some (Shape 0 0) /\
          exists decoded, string_view (strings (codecs m)) w path decoded /\
            code_filename m after co = Some decoded
      | Raised _ => True
      end).

  Lemma accepted source filename mode w co after :
    compile source filename mode w (Returned co) after ->
    exists kind path decoded before,
      mode = Some kind /\ kind <> Signature /\
      decode_call (codecs m) Filesystem None filename w (Returned path) before /\
      string_view (strings (codecs m)) before path decoded /\
      code_filename m after co = Some decoded /\
      code_shape ev after co = Some (Shape 0 0).
  Proof.
    unfold compile. rewrite chain_returned.
    intros (path & before & Hpath & (done & Hrun & Hdrop) & Hshape & decoded & Hview & Hname).
    destruct mode as [kind|]; last by destruct Hrun as [e [H _]]; discriminate.
    exists kind, path, decoded, before. split; first done. split; last auto.
    intros ->. unfold compile_object in Hrun. rewrite chain_returned in Hrun.
    destruct Hrun as (ticket & allocated & Hallocated & released & Hbody & Hfree).
    rewrite chain_returned in Hbody. destruct Hbody as (u & audited & Haudit & Hgenerate).
    rewrite chain_returned in Hgenerate.
    destruct Hgenerate as (tree & parsed & Hparse & e & H & _). discriminate.
  Qed.

  Lemma invalid source filename mode w out after :
    mode = None \/ mode = Some Signature ->
    compile source filename mode w out after -> exists e, out = Raised e.
  Proof.
    intros Hmode Hrun. destruct out as [co|e]; last eauto.
    destruct (accepted _ _ _ _ _ _ Hrun) as (kind & path & name & before & Hkind & Hneq & _).
    destruct Hmode; congruence.
  Qed.

  Definition execute source filename g :=
    chain (compile source filename (Some Expression))
      (fun co => cleanup drop co (eval_code ev (Env co g None))).

  (* Only the type of the supplied globals has to remain valid across
     compilation. An audit hook can still mutate the dictionary. *)
  Definition globals_ready source filename g w :=
    forall co mid, compile source filename (Some Expression) w (Returned co) mid ->
      dictionary ev mid g /\ mapping ev mid g.

  Lemma ready_to_evaluate source filename g w co mid :
    globals_ready source filename g w ->
    compile source filename (Some Expression) w (Returned co) mid ->
    valid ev mid (Env co g None) empty.
  Proof.
    intros Hglobals Hcompile.
    destruct (accepted _ _ _ _ _ _ Hcompile) as
      (kind & path & name & before & _ & _ & _ & _ & _ & Hshape).
    destruct (Hglobals _ _ Hcompile) as [Hd Hm].
    unfold valid. simpl. repeat split; try done.
    exists (Shape 0 0). auto.
  Qed.

  Lemma execution_error source filename g w e after :
    execute source filename g w (Raised e) after <->
    compile source filename (Some Expression) w (Raised e) after \/
    exists co mid failed,
      compile source filename (Some Expression) w (Returned co) mid /\
      eval_code ev (Env co g None) mid (Raised e) failed /\ drop co (Some e) failed after.
  Proof.
    unfold execute. rewrite chain_raised. split; intros [H|H]; auto.
    - destruct H as (co & mid & Hcompile & failed & Heval & Hdrop).
      right. exists co, mid, failed. auto.
    - destruct H as (co & mid & failed & Hcompile & Heval & Hdrop).
      right. exists co, mid. split; first done. exists failed. auto.
  Qed.
End Compilation.
