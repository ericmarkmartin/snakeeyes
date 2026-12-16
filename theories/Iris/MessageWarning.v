From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Warnings FormattedErrors.
From SnakeEyes.Iris Require Import Contract Effects Bind LengthConversion RootedCleanup MessageProduction.
Local Open Scope Z_scope.

Section Warning.
  Context {Σ : gFunctors} {W O E H V F B X : Type}.
  Variable m : warning_format W O E.
  Variable which : warning_kind.
  Variable runtime : W -> option E -> iProp Σ.
  Variable live : H -> option O -> iProp Σ.
  Variable level_value : V -> Z -> Prop.
  Variable fmt : F -> X -> iProp Σ.
  Variable source : B -> X -> iProp Σ.
  Variable loan : X -> iProp Σ.
  Variable message : X -> effect W O E.
  Local Notation given := (inputs fmt source loan).
  Local Notation status := (api_result unit E).
  Local Notation entry := (binding Σ (H * V * F * B) status).

  Definition spec (call : entry) :=
    (□ ∀ h v f b first level x w, ⌜level_value v level ∧ 0 < level ∧ allowed m which first w⌝ -∗
      live h first -∗ given f b x -∗ runtime w None -∗
      run_effect runtime call (h,v,f,b) (warn_message m which first level (message x)) w
        (λ _ _, live h first ∗ given f b x))%I.

  Variable hold : O -> iProp Σ.
  Variable make : binding Σ (F * B) (api_result O E).
  Variable issue : H -> V -> binding Σ O status.
  Variable drop : binding Σ O unit.

  (* Admissibility holds at entry. Deliver the warning in the world
     left by the formatter, with no assumption that a callback kept
     the old filters or even the same classes. *)
  Definition issue_spec :=
    (□ ∀ h v first level x w msg made, ⌜level_value v level ∧ 0 < level ∧
        allowed m which first w ∧ message x w (Returned msg) made⌝ -∗
      live h first -∗ hold msg -∗ runtime made None -∗
      run_effect runtime (issue h v) msg (deliver m which first level msg) made
        (λ _ _, hold msg ∗ live h first))%I.

  Definition implement : entry :=
    dispatch (λ a, chain_binding (invoke make (a.1.2,a.2) finish)
      (cleanup_binding (issue a.1.1.1 a.1.1.2) drop)).

  Theorem from_services :
    MessageProduction.spec runtime hold fmt source loan message make -∗
    issue_spec -∗ drop_value_spec runtime hold (Warnings.release (base m)) drop -∗
    spec implement.
  Proof.
    iIntros "#Hmake #Hissue #Hdrop !>" (h v f b first level x w (Hv & Hl & Ha)) "Hlive Hin Hw".
    iPoseProof ("Hmake" $! f b x w with "Hin Hw") as "H".
    iPoseProof (run_effect_frame with "Hlive H") as "H".
    iApply (run_then_drop runtime hold (Warnings.release (base m)) drop (issue h v)
      make (f,b) (message x) (deliver m which first level) w _ (λ _, live h first ∗ given f b x)%I
      with "Hdrop H").
    - by iIntros (e mid _) "[$ [$ _]]".
    - iIntros (msg made Hmade) "[Hlive [Hin Hmsg]] Hw".
      iPoseProof ("Hissue" $! h v first level x w msg made with "[] Hlive Hmsg Hw") as "H"; first done.
      iApply (run_effect_wand with "H"). iIntros (out final _) "[$ $]". iFrame.
  Qed.
End Warning.
