From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Objects.
From SnakeEyes.Iris Require Import Contract Ownership Reference RootList Size.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Pending.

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

  Definition bind_post (D : Z -> env) (P : Z -> Prop) Q w
      (r : api_result (length_value (maximum m)) Id) :=
    match r with
    | Returned n => (⌜P (length_Z n)⌝ ∗ evidence (D (length_Z n)) w)%I
    | Raised e => Q w (Raised e)
    end.

  (* Producing an object must supply its own root. This is separate
     from the receiver root returned by operation_typed. *)
  Definition object_post (D : Id -> env) (P : Id -> Prop) Q w (r : api_result Id Id) :=
    match r with
    | Returned y => (⌜P y⌝ ∗ root γ y ∗ evidence (D y) w)%I
    | Raised e => Q w (Raised e)
    end.

  Definition try_post Δ (D : Id -> env) (N : Prop) (P : Id -> Prop) w (out : api_result unit Id) :=
    match out with
    | Returned _ => (⌜N⌝ ∗ evidence Δ w)%I
    | Raised e => (⌜P e⌝ ∗ evidence (D e) w)%I
    end.

  (* No WP occurs in the typing judgment. At a call boundary the
     successor can change the refinements of all aliases, but cannot
     silently change any local's identity. *)
  Inductive typed_regs : env -> list Z -> code F -> post -> Prop :=
    | TyCopy Γ zs i x next Q :
        names Γ !! i = Some x ->
        typed_regs ((x,unknown)::Γ) zs next Q ->
        typed_regs Γ zs (Copy i next) Q
    | TyCall Γ Δ zs f i x next Q :
        names Γ !! i = Some x -> names Δ = names Γ ->
        operation_typed γ δ heap extra (invoke_callback m f) Γ x (call_post Δ Q) ->
        typed_regs Δ zs next Q ->
        typed_regs Γ zs (Call f i next) Q
    | TyLength Γ zs i x Q :
        names Γ !! i = Some x ->
        operation_typed γ δ heap extra (size_action m) Γ x (length_post Q) ->
        typed_regs Γ zs (ReturnLength i) Q
    | TyConstant Γ zs z Q :
        (∀ w, evidence Γ w -∗ Q w (Returned z)) ->
        typed_regs Γ zs (ReturnConstant z) Q
    | TyBindLength Γ (D : Z -> env) (P : Z -> Prop) zs i x next Q :
        names Γ !! i = Some x ->
        operation_typed γ δ heap extra (size_action m) Γ x (bind_post D P Q) ->
        (∀ z, P z -> names (D z) = names Γ) ->
        (∀ z, P z -> typed_regs (D z) (z::zs) next Q) ->
        typed_regs Γ zs (BindLength i next) Q
    | TyIfZero Γ zs i z yes no Q :
        zs !! i = Some z ->
        (z = 0%Z -> typed_regs Γ zs yes Q) ->
        (z ≠ 0%Z -> typed_regs Γ zs no Q) ->
        typed_regs Γ zs (IfZero i yes no) Q
    | TyReturnScalar Γ zs i z Q :
        zs !! i = Some z ->
        (∀ w, evidence Γ w -∗ Q w (Returned z)) ->
        typed_regs Γ zs (ReturnScalar i) Q
    | TyBindItem Γ (D : Id -> env) (P : Id -> Prop) zs i n x next Q :
        names Γ !! i = Some x ->
        operation_typed γ δ heap extra (read_payload m n) Γ x (object_post D P Q) ->
        (∀ y, P y -> names (D y) = y :: names Γ) ->
        (∀ y, P y -> typed_regs (D y) zs next Q) ->
        typed_regs Γ zs (BindItem i n next) Q
    | TyTryCall Γ Δ (D : Id -> env) (N : Prop) (P : Id -> Prop) zs f i x yes no Q :
        names Γ !! i = Some x -> names Δ = names Γ ->
        separate_indicator extra ->
        operation_typed γ δ heap extra (invoke_callback m f) Γ x (try_post Δ D N P) ->
        (∀ e, P e -> names (D e) = e :: names Γ) ->
        (N -> typed_regs Δ zs yes Q) ->
        (∀ e, P e -> typed_regs (D e) zs no Q) ->
        typed_regs Γ zs (TryCall f i yes no) Q
    | TyRaiseLocal Γ zs i e Q :
        names Γ !! i = Some e ->
        separate_indicator extra ->
        (∀ w, graph_runtime heap γ id extra w None -∗ evidence Γ w -∗
          ⌜exception_instance m w e⌝) ->
        (∀ w, evidence Γ w -∗ Q w (Raised e)) ->
        typed_regs Γ zs (RaiseLocal i) Q
    (* Logical alternatives do not change the local roots or execute
       a machine branch. Each proof handles the identical program. *)
    | TyCases Γ L R (A B : Prop) zs body Q :
        names Γ = names L -> names Γ = names R ->
        (∀ w, evidence Γ w -∗ (⌜A⌝ ∗ evidence L w) ∨ (⌜B⌝ ∗ evidence R w)) ->
        (A -> typed_regs L zs body Q) -> (B -> typed_regs R zs body Q) ->
        typed_regs Γ zs body Q.

  Definition typed Γ body Q := typed_regs Γ [] body Q.

  Context `{!invGS Σ}.

  Theorem typed_regs_sound Γ zs body Q :
    typed_regs Γ zs body Q -> ∀ w, owned Γ w -∗
      program_wp m δ (InFrame (names Γ) zs body) (final Q).
  Proof.
    intros Htyped. induction Htyped as
      [Γ zs i x next Q Hi _ IH|Γ Δ zs f i x next Q Hi Hnames Hcall _ IH|
       Γ zs i x Q Hi Hlength|Γ zs z Q Hpost|
       Γ D P zs i x next Q Hi Hbind Hnames _ IH|
       Γ zs i z yes no Q Hi _ IHyes _ IHno|Γ zs i z Q Hi Hpost|
       Γ D P zs i n x next Q Hi Hitem Hnames _ IH|
       Γ Δ D N P zs f i x yes no Q Hi Hnames Hsep Htry Hfailure _ IHyes _ IHno|
       Γ zs i e Q Hi Hsep Hvalid Hpost|
       Γ L R A B zs body Q HL HR Hcases _ IHleft _ IHright]; iIntros (w) "Hframe".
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
        rewrite /resume -Hnames. iApply (IH after). by iFrame.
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
    - have Hin : x ∈ names Γ by eapply list_elem_of_lookup_2.
      iPoseProof (run_typed γ δ heap extra _ _ _ _ w Hbind Hin with "Hframe") as "H".
      iApply (wp_bind_length m δ _ zs i x next _ Hi).
      iApply (run_wand (length_entry m δ) with "H").
      iIntros ([n|e]) "H"; iDestruct "H" as (after) "(Hlocals & Hw & HK)".
      + iDestruct "HK" as "[%HP Htypes]".
        rewrite /bind_result -(Hnames (length_Z n) HP).
        iApply (IH _ HP after). by iFrame.
      + iApply (program_update m δ).
        iMod (release_frame with "Hlocals Hw") as "Hw". iModIntro.
        iApply (program_finished m δ). iExists after. by iFrame.
    - iDestruct "Hframe" as "(Hlocals & Htypes & Htoken & Hw)".
      iApply (wp_branch m δ _ zs i z yes no w _ Hi with "Htoken").
      iIntros "Ht". iModIntro. rewrite /branch. destruct (decide (z = 0%Z)) as [Hz|Hz].
      + iApply (IHyes Hz w). by iFrame.
      + iApply (IHno Hz w). by iFrame.
    - iDestruct "Hframe" as "(Hlocals & Htypes & Htoken & Hw)".
      iApply (wp_scalar m δ _ zs i z w _ Hi with "Htoken"). iIntros "Htoken".
      iMod (release_frame γ δ heap extra (names Γ) w None with "Hlocals [$Htoken $Hw]") as "Hw".
      iModIntro. iExists w. iFrame "Hw". by iApply Hpost.
    - have Hin : x ∈ names Γ by eapply list_elem_of_lookup_2.
      iPoseProof (run_typed γ δ heap extra _ _ _ _ w Hitem Hin with "Hframe") as "H".
      iApply (wp_bind_item m δ _ zs i n x next _ Hi).
      iApply (run_wand (item_entry m δ n) with "H").
      iIntros ([y|e]) "H"; iDestruct "H" as (after) "(Hlocals & Hw & HK)".
      + iDestruct "HK" as "(%HP & Hy & Htypes)".
        rewrite /bind_object -(Hnames y HP).
        iApply (IH _ HP after). rewrite /frame (Hnames y HP) list_roots_cons. by iFrame.
      + iApply (program_update m δ).
        iMod (release_frame with "Hlocals Hw") as "Hw". iModIntro.
        iApply (program_finished m δ). iExists after. by iFrame.
    - have Hin : x ∈ names Γ by eapply list_elem_of_lookup_2.
      iPoseProof (run_typed γ δ heap extra _ _ _ _ w Htry Hin with "Hframe") as "H".
      iApply (wp_try_call m δ _ zs f i x yes no _ Hi).
      iApply (run_wand (callback_entry m δ f) with "H").
      iIntros ([[]|e]) "H"; iDestruct "H" as (after) "(Hlocals & Hw & HK)".
      + iEval (rewrite -Hnames) in "Hlocals".
        iDestruct "HK" as "[%HN Htypes]".
        rewrite /try_resume -Hnames. iApply (IHyes HN after). by iFrame.
      + iDestruct "HK" as "[%HP Htypes]". iDestruct "Hw" as "[Ht Hr]".
        iApply (wp_capture m δ _ zs e no after _ with "Ht"). iIntros "Ht".
        iDestruct (move_pending heap γ extra after e Hsep with "Hr") as "[He Hr]".
        iModIntro. rewrite -(Hfailure e HP). iApply (IHno e HP after).
        rewrite /frame (Hfailure e HP) list_roots_cons. by iFrame.
    - iDestruct "Hframe" as "(Hlocals & Htypes & Ht & Hr)".
      iAssert ⌜exception_instance m w e⌝%I as %Hok.
      { by iApply (Hvalid w with "Hr Htypes"). }
      iApply (wp_raise_local m δ _ zs i e w _ Hi Hok with "Ht"). iIntros "Ht".
      iMod (raise_from_locals heap γ extra w _ i e Hsep Hi with "Hlocals Hr") as "Hr".
      iModIntro. iExists w. iFrame "Ht Hr". by iApply Hpost.
    - iDestruct "Hframe" as "(Hlocals & Htypes & Ht & Hr)".
      iDestruct (Hcases w with "Htypes") as "[[%HA Hleft]|[%HB Hright]]".
      + rewrite HL. iApply (IHleft HA w). rewrite /frame -HL. by iFrame.
      + rewrite HR. iApply (IHright HB w). rewrite /frame -HR. by iFrame.
  Qed.

  Theorem typed_sound Γ body Q :
    typed Γ body Q -> ∀ w, owned Γ w -∗
      program_wp m δ (Running (names Γ) body) (final Q).
  Proof. apply typed_regs_sound. Qed.
End Rules.
