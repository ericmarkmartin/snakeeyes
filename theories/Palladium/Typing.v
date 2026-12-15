From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Objects.
From SnakeEyes.Iris Require Import Contract Ownership Reference RootList Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources.

Section Rules.
  Context {W Slot F : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.
  Variable m : runtime_model W Id Slot F.
  Variable γ : object_names.
  Variable δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation env := (environment Σ W Id).
  Local Notation post := (postcondition Σ W Id).
  Local Notation owned := (frame γ δ heap extra).
  Local Notation final := (returns γ δ heap extra).
  Implicit Types (Γ Δ : env) (Q : post).

  Definition call_post Δ Q w (r : api_result unit Id) :=
    match r with
    | Returned _ => evidence Δ w
    | Raised e => Q w (Raised e)
    end.
  Definition length_post Q w (r : api_result (length_value (maximum m)) Id) :=
    Q w (length_result r).

  (* No WP occurs in the typing judgment. At a call boundary the
     successor can change the refinements of all aliases, but cannot
     silently change any local's identity. *)
  Inductive typed : env -> code F -> post -> Prop :=
    | TyCopy Γ i x next Q :
        names Γ !! i = Some x ->
        typed ((x,unknown)::Γ) next Q ->
        typed Γ (Copy i next) Q
    | TyCall Γ Δ f i x next Q :
        names Γ !! i = Some x -> names Δ = names Γ ->
        operation_typed γ δ heap extra (invoke_callback m f) Γ x (call_post Δ Q) ->
        typed Δ next Q ->
        typed Γ (Call f i next) Q
    | TyLength Γ i x Q :
        names Γ !! i = Some x ->
        operation_typed γ δ heap extra (size_action m) Γ x (length_post Q) ->
        typed Γ (ReturnLength i) Q
    | TyConstant Γ z Q :
        (∀ w, evidence Γ w -∗ Q w (Returned z)) ->
        typed Γ (ReturnConstant z) Q.

  Context `{!invGS Σ}.

  Theorem typed_sound Γ body Q :
    typed Γ body Q -> ∀ w, owned Γ w -∗
      program_wp m δ (Running (names Γ) body) (final Q).
  Proof.
    intros Htyped. induction Htyped as
      [Γ i x next Q Hi _ IH|Γ Δ f i x next Q Hi Hnames Hcall _ IH|
       Γ i x Q Hi Hlength|Γ z Q Hpost]; iIntros (w) "Hframe".
    - iDestruct "Hframe" as "(Hlocals & Htypes & Htoken & Hw)".
      iApply (wp_copy m δ _ i x next w _ Hi with "Htoken"). iIntros "Htoken".
      iMod (copy_frame γ δ heap extra Γ w x with "[$Hlocals $Htypes $Htoken $Hw]") as "H".
      { by eapply list_elem_of_lookup_2. }
      iModIntro. by iApply (IH with "H").
    - have Hin : x ∈ names Γ by eapply list_elem_of_lookup_2.
      iPoseProof (run_typed γ δ heap extra _ _ _ _ w Hcall Hin with "Hframe") as "H".
      iApply (wp_call m δ _ f i x next _ Hi).
      iApply (run_wand (callback_entry m δ f) with "H").
      iIntros ([[]|e]) "H"; iDestruct "H" as (after) "(Hlocals & Hw & HK)".
      + iEval (rewrite -Hnames) in "Hlocals".
        rewrite /continuation -Hnames. iApply (IH after). by iFrame.
      + iApply (program_update m δ).
        iMod (release_frame with "Hlocals Hw") as "Hw". iModIntro.
        iApply (program_finished m δ). iExists after. by iFrame.
    - have Hin : x ∈ names Γ by eapply list_elem_of_lookup_2.
      iPoseProof (run_typed γ δ heap extra _ _ _ _ w Hlength Hin with "Hframe") as "H".
      iApply (wp_length m δ _ i x _ Hi). iApply (run_wand (length_entry m δ) with "H").
      iIntros (out) "H". iDestruct "H" as (after) "(Hlocals & Hw & HK)".
      iMod (release_frame with "Hlocals Hw") as "Hw". iModIntro.
      iExists after. by destruct out; iFrame.
    - iDestruct "Hframe" as "(Hlocals & Htypes & Htoken & Hw)".
      iApply (wp_constant m δ _ z w _ with "Htoken"). iIntros "Htoken".
      iMod (release_frame γ δ heap extra (names Γ) w None with "Hlocals [$Htoken $Hw]") as "Hw".
      iModIntro. iExists w. iFrame "Hw". by iApply Hpost.
  Qed.
End Rules.
