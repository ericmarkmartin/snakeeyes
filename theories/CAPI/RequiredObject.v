From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects ParseArgs ArgumentSlots
  GraphArguments RequiredObject.
From SnakeEyes.Iris Require Import Contract Ownership Methods CountedGraph
  GraphArguments RequiredObject.
From SnakeEyes.CAPI Require Import Unary Binding Stack OutputCall WithTemporary
  ParseArgs ArgumentSlots HandleTable HandleDrop RootPointer PositionCount.

Section Links.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable system typ : Id.
  Variable tab : table Id.
  Local Notation state := (counted γ ρ system typ).
  Local Notation ptr := (address tab).
  Local Notation word := (encode ptr).
  Local Notation checked := (testable γ tab).
  Local Notation raw := (λ y, val_of_loc (location tab y)).

  Definition get_slot : binding Σ loc val :=
    projected_binding (λ d : loc, (use{PtrOp} (Val d))%E) id.

  Definition acquire (fn : loc) : binding Σ val (option Id) :=
    caesium_binding (λ v, Call (Val fn) [Val v]) (λ v x, v = raw x).

  Definition give_back (fn : loc) : binding Σ (option Id) unit :=
    projected_binding (λ x, call_ptr fn (location tab x)) (λ _, tt).

  Lemma get_slot_ok : ⊢ reads_object cell word get_slot.
  Proof.
    iIntros (d x) "[%Hlayout Hd]". destruct Hlayout as [Hd Hv].
    iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd". by iFrame.
  Qed.

  Lemma acquire_ok fn x :
    promotes γ tab fn -∗ pins_object γ ρ system typ word checked (acquire fn) x.
  Proof.
    iIntros "Hpin" (h rs Hlive) "Hw".
    iPoseProof (wp_promote γ ρ system typ tab fn h rs x Hlive with "Hpin Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & Hx & Hw)".
    have Hnz := nonnull tab x.
    destruct (val_of_to_loc _ _ Hv) as [->|[_ Hz]]; last by rewrite Hz in Hnz.
    iExists (Some x). by iFrame.
  Qed.

  Lemma pin_first fn out :
    pin_when γ tab fn out -∗ success_refs
      (pins_object γ ρ system typ word checked (acquire fn)) out.
  Proof.
    destruct out; last by iIntros.
    iIntros "Hpin". by iApply (acquire_ok with "Hpin").
  Qed.

  Lemma wp_consume release t h rs err :
    drops γ tab release -∗ root γ t -∗ state h (rs ⊎ {[+ t +]}) err -∗
    WP call_ptr release (ptr t) {{ _, state h rs err }}.
  Proof.
    iIntros "#Hdrop Ht Hw".
    iApply ("Hdrop" $! (val_of_loc (ptr t)) (Some t) (λ _, state h rs err)
      with "[]"); first by iPureIntro; apply val_to_of_loc.
    iApply (counted_drop γ ρ id (reserve γ system typ) h rs err t _ with "Ht Hw").
    by iIntros "$".
  Qed.

  Lemma give_back_ok fn t :
    drops γ tab fn -∗ drops_argument γ ρ system typ (give_back fn) t.
  Proof.
    iIntros "Hdrop" (h rs err) "Ht Hw". by iApply (wp_consume with "Hdrop Ht Hw").
  Qed.

  (* Link the logical status split to the C branch. A failed parse
     reaches release directly, without loading a destination or
     requiring a promotion contract. *)
  Lemma output_branch fn release t d (r : report Id Id) v (Φ : val -> iProp Σ) :
    val_to_Z v i32 = Some (encode_result (λ _, 1%Z) 0%Z (status r)).1 ->
    run (consume get_slot (acquire fn) (give_back release) r) (d,t) (λ y, Φ (raw y)) -∗
    OutputCall.branch d fn (saved_pointer release Φ (ptr t)) v.
  Proof.
    intros Hv. cbn [consume run fst snd].
    destruct (status r) as [[]|e].
    - iIntros "H". iRight. iSplit; first done.
      iApply (wp_wand with "H"). iIntros (w) "H".
      iApply (wp_wand with "H"). iIntros (z) "H".
      iDestruct "H" as (y) "[-> H]". iFrame "H".
      iPureIntro. exists (location tab y). apply val_to_of_loc.
    - iIntros "H". iLeft. iSplit; first done. iSplit; last done.
      iPureIntro. exists NULL_loc. apply val_to_of_loc.
  Qed.
End Links.
