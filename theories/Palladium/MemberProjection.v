From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Text Interop CallStack
  Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame
  FrameControl FrameSteps FrameBody FrameProjection StackWP ParticipantSum MemberReadiness
  ParameterPlan KeywordPack KeywordNative KeywordGraph MemberLink.

Section Projection.
  Context `{EqDecision Name} {W V L Other Native C K : Type}
    `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state V Id)}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable steady : V -> V -> Prop.
  Variable high : expression_runtime W Id.
  Variable low : expression_runtime V Id.
  Variable bodies : L -> expression_body Name Id.
  Variable original : call_semantics W Id Id L Other.
  Variable tm : text_model V Id Id.
  Variable signature : V -> Id -> option (parameter_layout * list Id).
  Variable err : Id.
  Variable choose : Id -> list Id -> V -> destination (L + option keyword_shape) Native.
  Variable native : participant V Id Id (option Native) C K.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable private : V -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation frames := (frame_participant low bodies).
  Local Notation adapter := (keyword_participant tm signature err).
  Local Notation host := (participant_sum frames adapter).
  Local Notation p := (mixed choose host native).
  Local Notation m := (stack_semantics p).
  Local Notation actual := (replace_calls low (call m)).
  Local Notation graph := (λ v, heap (view v)).
  Local Notation resources := (λ v e, (extra (view v) e ∗ private v e)%I).
  Local Notation shared := (physical δ (graph_runtime graph γ id resources)).
  Local Notation linked := (call_spec m shared (root γ) (stack_call p δ)).
  Local Notation body k := (body_spec m shared (root γ) k (stack_body p δ k)).

  (* The old frame proof is only asked about Python frames which
     remain at their public labels. A replacement gets its own proof.
     The private interpretation carries evidence of being installed. *)
  Theorem project_frame_services :
    frame_projection view valid steady high actual ->
    (∀ key f xs v, choose f xs v = PythonFrame (inl key) ->
      resolve original f xs (view v) = PythonFrame key) ->
    (∀ key f xs w, resolve original f xs w = PythonFrame key ->
      stack_frame_ready high bodies original γ heap extra key f xs w) ->
    defaults_live graph signature ->
    (∀ w, live (heap w) err) ->
    (∀ w, extra w None ==∗ extra w (Some err)) ->
    (∀ v, private v None -∗ ⌜valid v⌝) ->
    (∀ v t e, valid v -> valid t -> steady v t -> private v None ==∗ private t e) ->
    (∀ v, steady v v) ->
    ⊢ □ ∀ label, linked -∗ body (PythonFrame label).
  Proof.
    intros Hprojection Hselected Hready Hdefaults Herr Hraise Hvalid Hprivate Hrefl.
    iApply (link_frame_services low bodies tm signature err choose native γ graph resources δ).
    - exact Hdefaults.
    - intros v. apply Herr.
    - iIntros (v) "[He Hprivate]".
      iDestruct (Hvalid with "Hprivate") as %Hv.
      iMod (Hraise with "He") as "He".
      iMod (Hprivate _ _ _ Hv Hv (Hrefl v) with "Hprivate") as "Hp".
      by iFrame.
    - iIntros "!>" (key f xs v Hsel) "Hf Hxs [Hs [He Hp]]".
      iDestruct (Hvalid with "Hp") as %Hv. iFrame. iPureIntro.
      apply (register_extended_frame low bodies host (left_member frames adapter)
        choose native γ view valid steady high original heap extra private
        key f xs v Hprojection Hprivate Hv).
      by apply Hready, Hselected.
  Qed.
End Projection.
