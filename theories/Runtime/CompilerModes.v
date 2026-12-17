From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Text Compilation
  CacheProgram CompilerStages CompilerLedger CompilerProgram CodeCertificate.

Definition family W O E := option start -> inputs -> effect W O E.
Definition project {W A O E T} (m : compiler W A O E T) : family W O E :=
  λ kind a,Compilation.compile m a.1 a.2 kind.

(* All starts share the file codec and the arena protocol. The
   source, filename and tree remain available to a signature error
   handler, while the invalid-start error needs none of them. *)
Record callbacks (S Id T : Type) := {
  file : text -> EffectProgram.program S Id Id;
  drop : Id -> option Id -> S -> S;
  allocate : EffectProgram.program S unit Id;
  free : unit -> option Id -> S -> S;
  notify : CompilerStages.source Id -> EffectProgram.program S unit Id;
  parse : start -> CompilerStages.source Id -> EffectProgram.program S T Id;
  emit : start -> CompilerStages.source Id * T -> EffectProgram.program S Id Id;
  invalid : S -> Id * S;
  unsupported : CompilerStages.source Id * T -> S -> Id * S
}.
Arguments file {S Id T} _.
Arguments drop {S Id T} _.
Arguments allocate {S Id T} _.
Arguments free {S Id T} _.
Arguments notify {S Id T} _.
Arguments parse {S Id T} _.
Arguments emit {S Id T} _.
Arguments invalid {S Id T} _.
Arguments unsupported {S Id T} _.

Section Modes.
  Context {S Id T : Type}.
  Variable c : callbacks S Id T.

  (* Reservation checks the start before allocating. An unknown
     start always fails this check, so no syntax or arena service
     is called. A signature does reach parsing and can fail there. *)
  Definition select (kind : option start) : CompilerProgram.callbacks S Id T := {|
    decode_file := file c;
    release := drop c;
    reserve := match kind with Some _ => allocate c | None => fail (invalid c) end;
    recycle := free c;
    report := notify c;
    parse_tree := match kind with
      | Some k => parse c k
      | None => λ _,fail (invalid c)
      end;
    produce := match kind with
      | Some Signature => λ a,fail (unsupported c a)
      | Some k => emit c k
      | None => λ _,fail (invalid c)
      end
  |}.

  Definition run kind := CompilerProgram.run (select kind).
  Definition public : family S Id Id :=
    λ kind,CompilerStages.compile (CompilerProgram.public (select kind)).

  Lemma filename_error kind a s e t :
    file c a.2 s = (Raised e,t) -> run kind a s = (Raised e,t).
  Proof.
    intros H. change (EffectProgram.bind (file c a.2)
      (CompilerProgram.with_file (select kind) a.1) s = (Raised e,t)).
    by rewrite /EffectProgram.bind H.
  Qed.

  Lemma invalid_start a s path u :
    file c a.2 s = (Returned path,u) ->
    run None a s = (Raised (invalid c u).1,drop c path (Some (invalid c u).1) (invalid c u).2).
  Proof.
    intros H. exact (CompilerProgram.no_arena (select None) a s path u _ _ H eq_refl).
  Qed.

  Lemma rejected_signature a tree s co t :
    write_code (CompilerProgram.public (select (Some Signature))) a tree s (Returned co) t -> False.
  Proof. intros [H _]. discriminate. Qed.

  Theorem accepted kind a s co t :
    public kind a s (Returned co) t -> ∃ k,kind = Some k ∧ k ≠ Signature.
  Proof.
    unfold public,CompilerStages.compile. rewrite chain_returned.
    intros (path & u & Hfile & Hrun).
    apply generated in Hrun as (op & au & tree & pr & v & w & Ho & _ & _ & He & _).
    destruct kind as [k|]; last by destruct Ho as [H _]; discriminate.
    exists k. split; first done. intros ->. exact (rejected_signature _ _ _ _ _ He).
  Qed.
End Modes.

Section Counts.
  Context {S T : Type} `{Countable Id}.
  Variable c : callbacks S Id T.

  Definition counted : family (world S Id) Id Id :=
    λ kind,CompilerStages.compile (CompilerProgram.counted (select c kind)).

  Lemma selected_exact kind a s rs out t :
    run c kind a s = (out,t) ->
    ∀ r after,counted kind a (s,rs) r after ↔
      r = out ∧ after = (t,register rs (issued Some out)).
  Proof. apply CompilerProgram.exact_counted. Qed.

  Theorem fails kind a s :
    kind = None ∨ kind = Some Signature -> ∃ e t,run c kind a s = (Raised e,t).
  Proof.
    intros Hkind. destruct (run c kind a s) as [[co|e] t] eqn:Hrun; last by exists e,t.
    have Hstep : public c kind a s (Returned co) t.
    { apply (CompilerProgram.run_ok _ a s). unfold run in Hrun. by rewrite Hrun. }
    destruct (accepted _ _ _ _ _ _ Hstep) as (k & Heq & Hk). destruct Hkind; congruence.
  Qed.

  Theorem rejected kind a s rs out after :
    kind = None ∨ kind = Some Signature ->
    counted kind a (s,rs) out after -> ∃ e t,out = Raised e ∧ after = (t,rs).
  Proof.
    intros Hkind. destruct (fails kind a s Hkind) as (e & t & Hrun).
    rewrite (selected_exact _ _ _ _ _ _ Hrun). intros [-> ->]. by exists e,t.
  Qed.
End Counts.
