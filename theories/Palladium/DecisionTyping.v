From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result.
From SnakeEyes.Iris Require Import Contract Ownership Size RootList.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Decision DecisionWP.

Section Typing.
  Context {W Slot Label F : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : Label -> runtime_action W Id bool.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation env := (environment Σ W Id).
  Local Notation post := (postcondition Σ W Id).
  Local Notation owned := (frame γ δ heap extra).
  Local Notation final := (returns γ δ heap extra).
  Implicit Types (Γ Δ : env) (Q : post).

  Definition decision_post (D : bool -> env) (P : bool -> Prop) Q w (out : api_result bool Id) :=
    match out with
    | Returned b => (⌜P b⌝ ∗ evidence (D b) w)%I
    | Raised e => Q w (Raised e)
    end.

  (* Each boolean result can carry a different refinement for each
     local. The branch cannot change the identities in those locals.
     An error skips both branches and returns all post-call evidence. *)
  Inductive decision_typed : env -> list Z -> decision Label F -> post -> Prop :=
    | TypeLeaf Γ zs body Q :
        typed_regs m γ δ heap extra Γ zs body Q ->
        decision_typed Γ zs (ThenRun body) Q
    | TypeDecision Γ (D : bool -> env) (P : bool -> Prop) zs test i x yes no Q :
        names Γ !! i = Some x ->
        operation_typed γ δ heap extra (ask test) Γ x (decision_post D P Q) ->
        (∀ b, P b -> names (D b) = names Γ) ->
        (∀ b, P b -> decision_typed (D b) zs (if b then yes else no) Q) ->
        decision_typed Γ zs (IfObject test i yes no) Q
    | DecisionCases Γ L R (A B : Prop) zs tree Q :
        names Γ = names L -> names Γ = names R ->
        (∀ w, evidence Γ w -∗ (⌜A⌝ ∗ evidence L w) ∨ (⌜B⌝ ∗ evidence R w)) ->
        (A -> decision_typed L zs tree Q) -> (B -> decision_typed R zs tree Q) ->
        decision_typed Γ zs tree Q.

  Context `{!invGS Σ}.

  Theorem decision_sound Γ zs tree Q :
    decision_typed Γ zs tree Q -> ∀ w, owned Γ w -∗
    decision_wp m ask δ (enter (names Γ) zs tree) (final Q).
  Proof.
    intros Htyped. induction Htyped as
      [Γ zs body Q Hbody|Γ D P zs test i x yes no Q Hi Hask Hnames _ IH|
       Γ L R A B zs tree Q HL HR Hcases _ IHleft _ IHright]; iIntros (w) "Hframe".
    - iApply wp_execute. by iApply (typed_regs_sound _ _ _ _ _ _ _ _ _ Hbody with "Hframe").
    - have Hin : x ∈ names Γ by eapply list_elem_of_lookup_2.
      iPoseProof (run_typed γ δ heap extra _ _ _ _ w Hask Hin with "Hframe") as "H".
      iApply (wp_if_object m ask δ _ _ test i x _ _ _ Hi).
      iApply (run_wand _ with "H"). iIntros ([b|e]) "H";
        iDestruct "H" as (after) "(Hlocals & Hw & HK)".
      + iDestruct "HK" as "[%Hb Henv]".
        iEval (rewrite -(Hnames b Hb)) in "Hlocals".
        rewrite /decided -(Hnames b Hb). iApply (IH b Hb after). by iFrame.
      + iApply wp_execute. iApply program_update.
        iMod (release_frame with "Hlocals Hw") as "Hw". iModIntro.
        iApply program_finished. iExists after. by iFrame.
    - iDestruct "Hframe" as "(Hlocals & Henv & Hw)".
      iDestruct (Hcases w with "Henv") as "[[%Ha HL]|[%Hb HR]]".
      + rewrite HL. iApply (IHleft Ha w). by iFrame.
      + rewrite HR. iApply (IHright Hb w). by iFrame.
  Qed.
End Typing.
