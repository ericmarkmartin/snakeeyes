From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Objects Text ParseArgs ArgumentSlots GraphArguments.
From SnakeEyes.Iris Require Import Contract Ownership GraphIndicator GraphHandles
  ParseArgs Positional GraphArguments.
From SnakeEyes.CAPI Require Import Reference HandleTable HandleDrop RootPointer CString
  AsciiConversion ParseArgs ArgumentSlots ArgumentWord.
Require SnakeEyes.CAPI.VaList.

Section Link.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable system typ : Id.
  Variable tab : table Id.
  Local Notation inspect_args := (inspect system typ).
  Local Notation model := (arguments system typ).
  Local Notation runtime := (argument_runtime γ ρ system typ).
  Local Notation ptr := (address tab).
  Local Notation addr := (λ _ : object_heap Id, ptr).
  Local Notation slots := (storage live addr).
  Local Notation receiver := (at_pointer tab (root γ)).
  Local Notation service := (port γ ρ system typ (encode ptr) put).

  Lemma receiver_ready p arg h :
    live_argument receiver p arg -∗ runtime h None -∗
    ⌜p = location tab arg ∧ GraphArguments.supplied h arg⌝.
  Proof.
    iIntros "Hx Hw". destruct arg as [x|]; last by iDestruct "Hx" as %Hp.
    iDestruct "Hx" as "[_ [-> Hx]]". iDestruct "Hw" as "[(%rs & Hs & _) _]".
    iDestruct (root_live with "Hs Hx") as %Hx. done.
  Qed.

  Lemma store_report h req ps old r
      (action : object_heap Id -> report Id Id -> object_heap Id -> Prop) :
    inspect_args h req = Some r -> fits system typ h (length ps) r ->
    action h r h -> cells ps old -∗ runtime h None -∗
    run service (req,ps) (result_post runtime slots action h ps old).
  Proof.
    iIntros (Hread Hfits Hstep) "Hs Hw".
    iPoseProof (report_words γ ρ system typ cell (encode ptr) put h req ps old r action
      Hread Hfits Hstep with "[] Hs Hw") as "H"; first iApply word_store.
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hresult) "[(%Hlen & Hwritten & %Hlive) Hw]".
    iExists after. iFrame "Hw". iSplit; first done.
    rewrite slots_equiv. iFrame "Hwritten". iSplit; first done.
    iPureIntro. destruct (status out); last done.
    rewrite Forall_forall in Hlive. apply Forall_forall. intros x Hx.
    split; [by apply Hlive|apply nonnull].
  Qed.

  (* The body reads the spelling and obtains output addresses from
     direct arguments or a cursor. The worker independently determines
     the report, destination updates and pending exception. *)
  Section Format.
    Context {A : Type}.
    Variable via : A -> list loc -> list loc.
    Variable cursor : A -> list loc -> iProp Σ.
    Variable how : convention.
    Variable n : nat.

    Definition formats fn : iProp Σ :=
      (□ ∀ f a ps p bytes arg Φ,
        ⌜valid how p bytes arg ∧ arity p = n ∧ length ps = n⌝ -∗
        name f bytes -∗ cursor a ps -∗
        run service (Format how arg bytes,ps) (λ r, name f bytes -∗ cursor a ps -∗ Φ r) -∗
        run (parse_entry (parse_call via fn)) (location tab arg,f,a,ps) Φ)%I.

    Theorem parse_api_from_words fn :
      formats fn -∗ parse_spec model runtime slots (live_argument receiver) name cursor how n
        (parse_entry (parse_call via fn)).
    Proof.
      iIntros "#Hfn !>" (q f a ps old p bytes arg h (Hvalid & Hn & Hlen)) "Hx Hf Ha Hs Hw".
      iDestruct (receiver_ready with "Hx Hw") as %[-> Harg].
      iDestruct (current_closed γ id (indicator_state ρ (reserve γ system typ)) with "Hw")
        as %Hclosed.
      destruct (parse_answer system typ how p arg bytes h Hvalid Hclosed Harg)
        as (r & Hr & Hfits & Haction).
      rewrite Hn -Hlen in Hfits.
      iApply ("Hfn" $! f a ps p bytes arg _ with "[] Hf Ha"); first done.
      iPoseProof (store_report h (Format how arg bytes) ps old r
        (parse model how p arg) Hr Hfits (proj2 (Haction r h) (conj eq_refl eq_refl))
        with "Hs Hw") as "H".
      iApply (run_wand with "H"). by iIntros (out) "H Hf Ha"; iFrame.
    Qed.
  End Format.

  Definition unpacker n fn : iProp Σ :=
    (□ ∀ f lo hi ps t bytes min max Φ,
      ⌜count lo min ∧ count hi max ∧ (min <= max <= n)%nat ∧ length ps = n⌝ -∗
      optional_cstring_fraction f bytes -∗
      run service (Counts (Some t) min max,ps) (λ r, optional_cstring_fraction f bytes -∗ Φ r) -∗
      run (parse_entry (unpack_call fn)) (ptr t,f,lo,hi,ps) Φ)%I.

  Theorem unpack_api_from_words n fn :
    unpacker n fn -∗ unpack_api live addr model runtime receiver n fn.
  Proof.
    iIntros "#Hfn !>" (q f lo hi ps old t bytes min max h (Hlo & Hhi & Hbounds & Hlen))
      "Hx Hf Hs Hw".
    iDestruct (receiver_ready with "Hx Hw") as %[-> _].
    iDestruct (current_closed γ id (indicator_state ρ (reserve γ system typ)) with "Hw")
      as %Hclosed.
    destruct (unpack_answer system typ n t min max h (proj2 Hbounds) Hclosed)
      as (r & Hr & Hfits & Haction). rewrite -Hlen in Hfits.
    iApply ("Hfn" $! f lo hi ps t bytes min max _ with "[] Hf"); first done.
    iPoseProof (store_report h (Counts (Some t) min max) ps old r
      (unpack_tuple model min max t) Hr Hfits (proj2 (Haction r h) (conj eq_refl eq_refl))
      with "Hs Hw") as "H".
    iApply (run_wand with "H"). by iIntros (out) "H Hf"; iFrame.
  Qed.

  Theorem promote_api_from_graph fn :
    promotes γ tab fn -∗
    xnewref_spec runtime (at_pointer tab (testable γ tab)) live addr fn.
  Proof.
    iIntros "Hfn". iApply (promotion_api with "[] Hfn").
    iApply (promote_ok γ ρ system typ).
  Qed.
End Link.
