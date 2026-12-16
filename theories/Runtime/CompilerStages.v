From Stdlib Require Import ssreflect Setoid.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectRefinement
  Text Codecs FrameScopes Evaluation Compilation ScopedCall.

(* A fixed recognized start symbol. Parsing and code generation are
   external effects, including any callbacks and their exceptions.
   T is an implementation's private representation of a syntax tree.
   A unit ticket denotes one arena, scoped dynamically in the world. *)
Definition inputs := (text * text)%type.
Definition source (O : Type) := (text * O)%type.
Record profile (W O E T : Type) := {
  filename : text -> effect W O E;
  retire : O -> option E -> W -> W -> Prop;
  open_arena : effect W unit E;
  close_arena : unit -> option E -> W -> W -> Prop;
  notify : source O -> effect W unit E;
  read_tree : source O -> effect W T E;
  write_code : source O -> T -> effect W O E
}.
Arguments filename {W O E T} _.
Arguments retire {W O E T} _.
Arguments open_arena {W O E T} _.
Arguments close_arena {W O E T} _.
Arguments notify {W O E T} _.
Arguments read_tree {W O E T} _.
Arguments write_code {W O E T} _.

Section Compile.
  Context {W O E T : Type}.
  Variable p : profile W O E T.

  Definition generate a :=
    chain (notify p a) (λ _,chain (read_tree p a) (write_code p a)).
  Definition inside a := scoped (open_arena p) (λ _,generate a) (close_arena p).
  Definition with_file raw path := cleanup (retire p) path (inside (raw,path)).
  Definition compile (a : inputs) := chain (filename p a.2) (with_file a.1).

  (* A certificate is checked only on success. Its worlds straddle
     all compiler stages including both cleanup operations. *)
  Definition fields (cert : W -> O -> O -> W -> Prop) :=
    ∀ a s path u co t,filename p a.2 s (Returned path) u ->
      with_file a.1 path u (Returned co) t -> cert u path co t.

  Lemma arena_error a s e t :
    effect_at (open_arena p) s (Raised e) t ->
    effect_at (inside a) s (Raised e) t.
  Proof. intros He. by apply chain_error_at. Qed.

  Lemma audit_error a s u e v :
    effect_at (open_arena p) s (Returned tt) u ->
    effect_at (notify p a) u (Raised e) v ->
    ∀ out t,inside a s out t ↔ out = Raised e ∧ close_arena p tt (Some e) v t.
  Proof.
    intros Hopen Haudit out t. unfold inside,scoped.
    rewrite (chain_at _ _ _ _ _ Hopen). split.
    - intros (w & Hgen & Hd).
      have Hstop : effect_at (generate a) u (Raised e) v by apply chain_error_at.
      apply Hstop in Hgen as [-> ->]. done.
    - intros [-> Hd]. exists v. split; last done. by exists (Raised e),v; split; [apply Haudit|].
  Qed.

  Variable q : profile W O E T.
  Record compatible := {
    path_ok : ∀ file,refines (filename p file) (filename q file);
    drop_ok : subrelease (retire p) (retire q);
    allocate_ok : refines (open_arena p) (open_arena q);
    free_ok : subrelease (close_arena p) (close_arena q);
    audit_ok : ∀ a,refines (notify p a) (notify q a);
    parse_ok : ∀ a,refines (read_tree p a) (read_tree q a);
    emit_ok : ∀ a t,refines (write_code p a t) (write_code q a t)
  }.
End Compile.

Section Refinement.
  Context {W O E T : Type}.
  Variable p q : profile W O E T.
  Variable Hstage : compatible p q.

  Lemma refine_file raw path :
    refines (with_file p raw path) (with_file q raw path).
  Proof.
    apply refines_cleanup; first apply (drop_ok _ _ Hstage).
    apply refines_chain; first apply (allocate_ok _ _ Hstage). intros [].
    apply refines_cleanup; first apply (free_ok _ _ Hstage).
    apply refines_chain; first apply (audit_ok _ _ Hstage). intros [].
    apply refines_chain; [apply (parse_ok _ _ Hstage)|apply (emit_ok _ _ Hstage)].
  Qed.

  Lemma refine a : refines (compile p a) (compile q a).
  Proof. apply refines_chain; [apply (path_ok _ _ Hstage)|apply refine_file]. Qed.
End Refinement.

Section Model.
  Context {W A O E T : Type}.
  Variable m : compiler W A O E T.
  Variable kind : start.

  Definition project : profile W O E T := {|
    filename := decode_call (codecs m) Filesystem None;
    retire := release (frames (evaluator_model m));
    open_arena := arena m;
    close_arena := free_arena m;
    notify := λ a,audit m a.1 a.2;
    read_tree := λ a,parse m a.1 a.2 kind;
    write_code := λ a,Compilation.generate m a.2 kind
  |}.

  Definition certificate u path co t :=
    code_shape (evaluator_model m) t co = Some (Shape 0 0) ∧
      ∃ decoded,string_view (strings (codecs m)) u path decoded ∧ code_filename m t co = Some decoded.

  (* The public contract also requires the code shape and filename.
     An implementation cannot claim either from having called emit. *)
  Theorem specialize p a :
    compatible p project -> fields p certificate ->
    refines (compile p a) (Compilation.compile m a.1 a.2 (Some kind)).
  Proof.
    intros Hstage Hfield s out t (first & u & Hfile & Hrest). exists first,u.
    split; first exact (path_ok _ _ Hstage _ s first u Hfile).
    destruct first as [path|e]; last done. split.
    - exact (refine_file p project Hstage _ _ u out t Hrest).
    - destruct out as [co|err]; last done. exact (Hfield a s path u co t Hfile Hrest).
  Qed.

  Theorem projection a :
    refines (Compilation.compile m a.1 a.2 (Some kind)) (compile project a).
  Proof.
    intros s out t (r & u & Hfile & Hrest). exists r,u. split; first done.
    destruct r; last done. exact (proj1 Hrest).
  Qed.
End Model.
