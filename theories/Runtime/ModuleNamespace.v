From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectRefinement OnFailure
  Mutation Names Modules FrameScopes Evaluation ImportCache ImportExecution.

Record profile (W O E : Type) := {
  acquire : O -> effect W O E;
  field : W -> O -> option O;
  has_builtins : O -> effect W bool E;
  install : O -> effect W unit E;
  retain : O -> effect W O E;
  remove : O -> E -> W -> E -> W -> Prop;
  release : O -> option E -> W -> W -> Prop
}.
Arguments acquire {W O E} _.
Arguments field {W O E} _.
Arguments has_builtins {W O E} _.
Arguments install {W O E} _.
Arguments retain {W O E} _.
Arguments remove {W O E} _.
Arguments release {W O E} _.

Section Namespace.
  Context {W O E : Type}.
  Variable p : profile W O E.

  (* The dictionary field is borrowed while the module is live. Its
     independent occurrence is acquired only after ensuring builtins. *)
  Definition ensure d := chain (has_builtins p d)
    (λ b s, if b then succeed tt s else install p d s).
  Definition prepare d := chain (ensure d) (λ _,retain p d).
  Definition guarded name d := OnFailure.on_failure (prepare d) (remove p name).
  Definition obtain name obj : effect W O E := λ s out t,
    ∃ d,field p s obj = Some d ∧ cleanup (release p) obj (guarded name d) s out t.
  Definition namespace name := chain (acquire p name) (obtain name).

  (* Profiles for an implementation must justify the borrowed read at
     the post-acquisition world, including after a reentrant insertion. *)
  Definition readable := ∀ name obj s t,
    acquire p name s (Returned obj) t -> is_Some (field p t obj).

  Lemma ready d s t :
    ensure d s (Returned tt) t ↔
      has_builtins p d s (Returned true) t ∨
      (∃ u,has_builtins p d s (Returned false) u ∧ install p d u (Returned tt) t).
  Proof.
    rewrite /ensure chain_returned. split.
    - intros ([|] & u & H & Hr).
      + destruct Hr as [_ ->]. by left.
      + right. by exists u.
    - intros [H|(u & H & Hi)]; [by exists true,t|by exists false,u].
  Qed.
End Namespace.

Section Model.
  Context {W A O P E : Type}.
  Variable m : execution_model W A O P E.
  Local Notation reg := (registry m).
  Local Notation ops := (module_ops reg).
  Local Notation env := (frames (engine m)).

  Definition project : profile W O E := {|
    acquire := add_ref reg;
    field := λ w obj,namespace_dict <$> modules ops w obj;
    has_builtins := λ d,key_call (tables m) (ContainsKey Dictionary) d (builtins_key m);
    install := λ d w,write_call (writes (names ops)) DictWrite d (builtins_key m)
      (Some (builtins env w (current env w))) w;
    retain := succeed;
    remove := ImportExecution.remove m;
    release := release_value ops
  |}.

  Lemma ensure_exact d : ensure project d = ensure_builtins m d.
  Proof. reflexivity. Qed.

  Theorem namespace_exact name s out t :
    namespace project name s out t ↔ module_dict m name s out t.
  Proof.
    unfold namespace,module_dict. split; intros ([obj|e] & u & H & Hr).
    - exists (Returned obj),u. split; first done.
      destruct Hr as (d & Hfield & Hdrop).
      cbn [project field] in Hfield. destruct (modules ops u obj) as [data|] eqn:Hd;
        last discriminate. injection Hfield as <-. by exists data.
    - by exists (Raised e),u.
    - exists (Returned obj),u. split; first done.
      destruct Hr as (data & Hfield & Hdrop).
      exists (namespace_dict data). split; last done. cbn [project field]. by rewrite Hfield.
    - by exists (Raised e),u.
  Qed.
End Model.

Section Preserve.
  Context {W O E : Type}.
  Variable p q : profile W O E.
  Record compatible := {
    acquire_ok : ∀ name,refines (acquire p name) (acquire q name);
    field_ok : ∀ t obj d,field p t obj = Some d -> field q t obj = Some d;
    test_ok : ∀ d,refines (has_builtins p d) (has_builtins q d);
    install_ok : ∀ d,refines (install p d) (install q d);
    retain_ok : ∀ d,refines (retain p d) (retain q d);
    remove_ok : ∀ name old s e t,remove p name old s e t -> remove q name old s e t;
    release_ok : subrelease (release p) (release q)
  }.

  Theorem refine name : compatible -> refines (namespace p name) (namespace q name).
  Proof.
    intros H. apply refines_chain; first apply (acquire_ok H).
    intros obj s out t (d & Hd & Hrun). exists d. split; first by apply (field_ok H).
    revert Hrun. apply refines_cleanup; first apply (release_ok H).
    apply refines_failure; last apply (remove_ok H).
    apply refines_chain; [|intros; apply (retain_ok H)].
    apply refines_chain; first apply (test_ok H).
    intros [|]; [apply refines_same|apply (install_ok H)].
  Qed.
End Preserve.
