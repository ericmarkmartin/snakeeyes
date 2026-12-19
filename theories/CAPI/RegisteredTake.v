From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects CacheProgram.
From SnakeEyes.Iris Require Import Ownership RegisteredReply RegisteredTake RegisteredProbe
  PrivateReply GraphIndicator.
From SnakeEyes.CAPI Require Import Exception Reference HandleTable HandleDrop RootPointer
  ProbeLink RegisteredProbe.

Section Take.
  Context {S : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Variable tab : table Id.
  Local Notation current := (registered γ pool η).
  Local Notation owned := (at_pointer tab (testable γ tab)).
  Local Notation hidden := (private_roots γ pool η).
  Local Notation kind := (λ _ : world S Id,λ e,address tab (pending_class pool e)).

  Definition transfers := returns tab (RegisteredTake.take (S:=S) γ pool η).

  Theorem wp_take fn s rs err :
    transfers fn -∗ current (s,rs) err -∗
    WP Call (Val fn) [] {{ v,optional_ref owned err v ∗ current (s,register rs err) None }}.
  Proof.
    iIntros "#Htake Hw". iPoseProof (run_take γ pool η s rs err with "Hw") as "H".
    iApply (wp_wand with "(Htake H)"). iIntros (v) "H".
    iDestruct "H" as (key Hv) "(Ht & [-> Hr] & $)".
    iApply (attach_check γ tab err v with "[Hr] Ht"). destruct err as [e|]; last done.
    have Hnz := nonnull tab e. iExists (address tab e). by iFrame.
  Qed.

  Theorem api fn :
    transfers fn -∗ get_raised_spec hidden owned fn.
  Proof.
    iIntros "#H !>" (s err) "Hw". iDestruct "Hw" as (rs) "Hw".
    iPoseProof (wp_take fn s rs err with "H Hw") as "Hresult".
    iApply (wp_wand with "Hresult"). iIntros (v) "[$ Hw]".
    by iExists (register rs err).
  Qed.

  (* The first probe borrows the class. The getter transfers the
     instance, so the second probe observes a clear indicator. *)
  Theorem wp_inspect fn lookup s rs err :
    transfers fn -∗ probe (S:=S) γ η tab lookup -∗ current (s,rs) err -∗
    WP Call (Val lookup) [] {{ v,⌜indicator_value kind (s,rs) err v⌝ ∗
      WP Call (Val fn) [] {{ u,optional_ref owned err u ∗
        WP Call (Val lookup) [] {{ z,⌜val_to_loc z = Some NULL_loc⌝ ∗
          current (s,register rs err) None }} }} }}.
  Proof.
    iIntros "#Htake Hlookup Hw".
    iPoseProof (RegisteredProbe.occurred γ pool η tab lookup with "Hlookup") as "#Hprobe".
    iApply (wp_wand with "(Hprobe Hw)"). iIntros (v) "[$ Hw]".
    iPoseProof (wp_take fn s rs err with "Htake Hw") as "Hresult".
    iApply (wp_wand with "Hresult"). iIntros (u) "[$ Hw]".
    by iApply ("Hprobe" with "Hw").
  Qed.
End Take.
