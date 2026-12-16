From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Text Interop CallStack
  Participants CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding StackWP ParticipantWP
  StackLink ParticipantSum ParameterPlan KeywordPack KeywordNative KeywordGraph KeywordMemberWP.

Definition native_keyword {Frame} (tag : option keyword_shape) : destination Frame keyword_shape :=
  match tag with Some shape => NativeEntry shape | None => OtherEntry end.

Section Stack.
  Context {W Frame A B : Type}
    `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable tm : text_model W Id Id.
  Variable signature : W -> Id -> option (parameter_layout * list Id).
  Variable err : Id.
  Variable choose : Id -> list Id -> W -> destination Frame keyword_shape.
  Variable python : participant W Id Id Frame A B.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation native := (keyword_participant tm signature err).
  Local Notation p := (mixed choose python native).
  Local Notation m := (stack_semantics p).
  Local Notation hold := (root γ).
  Local Notation runtime := (graph_runtime heap γ id extra).
  Local Notation shared := (physical δ runtime).
  Local Notation linked := (call_spec m shared hold (stack_call p δ)).
  Local Notation body k := (body_spec m shared hold k (stack_body p δ k)).
  Local Notation token := (machine_token (W:=W) (Id:=Id) δ).
  Local Notation wp := (stack_wp p δ).
  Local Notation member := (native_member choose python native).

  Lemma resume_keywords ks out w Φ :
    token (w,pending out) -∗
    (token (w,pending out) ==∗ wp (Returning out ks) Φ) -∗
    wp (Returning out (inr tt :: ks)) Φ.
  Proof. apply (resume_keyword_member tm signature err p member δ). Qed.

  Hypothesis Hdefaults : defaults_live heap signature.
  Hypothesis Herr : ∀ w, live (heap w) err.
  Hypothesis Hraise : ∀ w, extra w None ==∗ extra w (Some err).

  (* One dispatch step opens the adapter. It either reports a
     reserved error, or lends the assigned values to a nested call
     at the same stack and closes the loans after resumption. *)
  Theorem keyword_body shape :
    linked -∗ body (native_keyword shape).
  Proof.
    apply (keyword_member_body tm signature err p member γ heap extra δ Hdefaults Herr Hraise).
  Qed.

  Theorem link_keyword_stack :
    (□ ∀ key, linked -∗ body (PythonFrame key)) -∗ linked.
  Proof.
    iIntros "#Hpython". iApply (link_stack p δ m runtime hold); first done.
    iIntros "!>" ([key|shape|]) "#Hlinked".
    - by iApply "Hpython".
    - by iApply (keyword_body (Some shape)).
    - by iApply (keyword_body None).
  Qed.
End Stack.
