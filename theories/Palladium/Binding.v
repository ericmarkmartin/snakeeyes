From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length.
From SnakeEyes.Iris Require Import Contract Publication Size.
From SnakeEyes.Palladium Require Import Language Execution.

Section Operations.
  Context {W Id A : Type} `{!ghost_varG Σ (machine_state W Id)}.
  Variable δ : gname.
  Local Notation token := (machine_token (W := W) (Id := Id) δ).
  Local Notation result := (api_result A Id).
  Variable action : Id -> W -> result -> W -> Prop.

  Definition enabled x w := ∃ r after, action x w r after.

  (* An operation must be able to step, and the continuation must
     support every successor. Providing one convenient witness alone
     would give an unsound lifting rule for nondeterministic callbacks. *)
  Definition transition_binding : binding Σ Id result.
  Proof.
    refine {| run := λ x Φ, (∃ w, token (w,None) ∗ ⌜enabled x w⌝ ∗
      (∀ r after, ⌜action x w r after⌝ -∗
        token (after,pending_error r) ==∗ Φ r))%I |}.
    iIntros (x Φ Ψ) "H Hk". iDestruct "H" as (w) "(Hw & %Hprogress & H)".
    iExists w. iFrame "Hw". iSplit; first done. iIntros (r after Hstep) "Hafter".
    iMod ("H" with "[] Hafter") as "H"; first done.
    iModIntro. by iApply "Hk".
  Defined.

  Variable runtime : W -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.

  Definition physical w err := (token (w,err) ∗ runtime w err)%I.

  Definition supports_action : iProp Σ :=
    (□ ∀ x w, hold x -∗ runtime w None -∗ ⌜enabled x w⌝ ∗
      (∀ r after, ⌜action x w r after⌝ ==∗ hold x ∗ runtime after (pending_error r)))%I.

  Lemma implement_action :
    supports_action -∗
    unary_spec physical (logical_handle hold) action transition_binding.
  Proof.
    iIntros "#H !>" (p x w) "[-> Hx] [Ht Hw]".
    iDestruct ("H" with "Hx Hw") as "[%Hen Hstep]".
    iExists w. iFrame "Ht". iSplit; first done.
    iIntros (r after Hr) "Ht". iMod ("Hstep" $! r after with "[]") as "[Hx Hw]"; first done.
    iModIntro. iExists after. by iFrame.
  Qed.
End Operations.

Section Instructions.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Context `{!ghost_varG Σ (machine_state W Id)}.
  Variable δ : gname.

  Definition callback_entry f := transition_binding δ (invoke_callback m f).
  Definition length_entry := transition_binding δ (size_action m).
  Definition item_entry n := transition_binding δ (read_payload m n).

  Lemma implement_length runtime hold :
    supports_action (size_action m) runtime hold -∗
    generic_size_spec (maximum m) (lookup_length m) (missing_length m) (invoke_length m)
      (physical δ runtime) (logical_handle hold) length_entry.
  Proof. apply implement_action. Qed.

  Context `{!invGS Σ}.
  Local Notation eval := (program_wp m δ).

  Lemma wp_call {zs} xs f i x next Φ :
    xs !! i = Some x ->
    run (callback_entry f) x (λ r, eval (resume xs zs next r) Φ) -∗
    eval (InFrame xs zs (Call f i next)) Φ.
  Proof.
    iIntros (Hi) "H". iDestruct "H" as (w) "(Hw & %Hen & Hstep)".
    iApply (program_step m δ (InFrame xs zs (Call f i next)) (w,None) Φ with "Hw").
    { destruct Hen as (r & after & Hcall).
      do 2 eexists. eapply CallStep; [exact Hi|exact Hcall]. }
    iIntros (q τ Hstep) "Hw".
    inversion Hstep as [|zs0 ys g j y body w0 r after Hy Hact| | | | | | | | |]; subst.
    replace y with x in Hact by congruence.
    iApply ("Hstep" $! r after with "[] Hw"). done.
  Qed.

  Lemma wp_length {zs} xs i x Φ :
    xs !! i = Some x ->
    run length_entry x (λ r, |==> Φ (length_result r))%I -∗ eval (InFrame xs zs (ReturnLength i)) Φ.
  Proof.
    iIntros (Hi) "H". iDestruct "H" as (w) "(Hw & %Hen & Hstep)".
    iApply (program_step m δ (InFrame xs zs (ReturnLength i)) (w,None) Φ with "Hw").
    { destruct Hen as (r & after & Hcall).
      do 2 eexists. eapply LengthStep; [exact Hi|exact Hcall]. }
    iIntros (q τ Hstep) "Hw".
    inversion Hstep as [| |zs0 ys j y w0 r after Hy Hact| | | | | | | |]; subst.
    replace y with x in Hact by congruence.
    iMod ("Hstep" $! r after with "[] Hw") as ">H"; first done.
    iModIntro. by iApply program_finished.
  Qed.
  Lemma wp_bind_length xs zs i x next Φ :
    xs !! i = Some x ->
    run length_entry x (λ r, eval (bind_result xs zs next r) Φ) -∗
    eval (InFrame xs zs (BindLength i next)) Φ.
  Proof.
    iIntros (Hi) "H". iDestruct "H" as (w) "(Hw & %Hen & Hstep)".
    iApply (program_step m δ (InFrame xs zs (BindLength i next)) (w,None) Φ with "Hw").
    { destruct Hen as (r & after & Hcall).
      do 2 eexists. eapply BindLengthStep; [exact Hi|exact Hcall]. }
    iIntros (q τ Hstep) "Hw".
    inversion Hstep as [| | | |zs0 ys j y body w0 r after Hy Hact| | | | | |]; subst.
    replace y with x in Hact by congruence.
    iApply ("Hstep" $! r after with "[] Hw"). done.
  Qed.

  Lemma wp_bind_item xs zs i n x next Φ :
    xs !! i = Some x ->
    run (item_entry n) x (λ r, eval (bind_object xs zs next r) Φ) -∗
    eval (InFrame xs zs (BindItem i n next)) Φ.
  Proof.
    iIntros (Hi) "H". iDestruct "H" as (w) "(Hw & %Hen & Hstep)".
    iApply (program_step m δ (InFrame xs zs (BindItem i n next)) (w,None) Φ with "Hw").
    { destruct Hen as (r & after & Hcall).
      do 2 eexists. eapply BindItemStep; [exact Hi|exact Hcall]. }
    iIntros (q τ Hstep) "Hw".
    inversion Hstep as [| | | | | | |zs0 ys j k y body w0 r after Hy Hact | | |]; subst.
    replace y with x in Hact by congruence.
    iApply ("Hstep" $! r after with "[] Hw"). done.
  Qed.

  Lemma wp_try_call xs zs f i x success failure Φ :
    xs !! i = Some x ->
    run (callback_entry f) x (λ r, eval (try_resume xs zs success failure r) Φ) -∗
    eval (InFrame xs zs (TryCall f i success failure)) Φ.
  Proof.
    iIntros (Hi) "H". iDestruct "H" as (w) "(Hw & %Hen & Hstep)".
    iApply (program_step m δ (InFrame xs zs (TryCall f i success failure)) (w,None) Φ with "Hw").
    { destruct Hen as (r & after & Hcall).
      do 2 eexists. eapply TryCallStep; [exact Hi|exact Hcall]. }
    iIntros (q τ Hstep) "Hw".
    inversion Hstep as [| | | | | | | |zs0 ys g j y yes no w0 r after Hy Hact| |]; subst.
    replace y with x in Hact by congruence.
    iApply ("Hstep" $! r after with "[] Hw"). done.
  Qed.
End Instructions.
