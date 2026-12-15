From iris.base_logic.lib Require Import iprop ghost_map invariants.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects BufferLayout BufferAccess BufferCopy MemoryViews.
From SnakeEyes.Iris Require Import Contract Effects MemoryViewStorage.
Local Open Scope Z_scope.

Section Views.
  Context {Σ : gFunctors} {W O B K T E G H P N : Type}.
  Variable m : view_model W O B K T E G.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable mode_value : N -> mode -> Prop.
  Variable order_value size_value : N -> Z -> Prop.
  Variable points_to : P -> B -> Prop.
  Variable descriptor : P -> option (buffer B) -> iProp Σ.
  Variable backing_loan : buffer B -> iProp Σ.
  Variable claim : G -> buffer B -> iProp Σ.
  Local Notation result := (api_result O E).

  (* The raw source is transferred to the managed group. A successful
     result returns the right to recover it at group retirement. *)
  Definition loan_input (arg : option (buffer B)) : iProp Σ :=
    match arg with
    | None => emp%I
    | Some b => (⌜raw_descriptor b⌝ ∗ backing_loan b)%I
    end.

  Definition after_loan (arg : option (buffer B)) (out : result) after : iProp Σ :=
    match arg, out with
    | None, _ => emp%I
    | Some b, Raised _ => backing_loan b
    | Some b, Returned y =>
        (∃ g, ⌜view_at m after y = Some (OpenView g (complete b)) ∧
               backing m after g = Some (External b)⌝ ∗ claim g b)%I
    end.

  Definition buffer_spec (entry : binding Σ P result) :=
    (□ ∀ p arg w, descriptor p arg -∗ loan_input arg -∗ runtime w None -∗
       run_effect runtime entry p (from_buffer m arg) w
         (λ out after, descriptor p arg ∗ after_loan arg out after))%I.

  Definition memory_spec (entry : binding Σ (P * N * N) result) :=
    (□ ∀ p len flag base n how w,
       ⌜points_to p base ∧ size_value len n ∧ 0 <= n ∧ mode_value flag how⌝ -∗
       backing_loan (raw_bytes base n how) -∗ runtime w None -∗
       run_effect runtime entry (p,len,flag) (from_memory m base n how) w
         (after_loan (Some (raw_bytes base n how))))%I.

  Definition object_spec (entry : binding Σ H result) :=
    unary_spec runtime receiver (from_object m) entry.

  Definition contiguous_spec (entry : binding Σ (H * N * N) result) :=
    (□ ∀ h flag code x how order w,
       ⌜mode_value flag how ∧ order_value code order ∧ valid_order order⌝ -∗
       receiver h x -∗ runtime w None -∗
       run_effect runtime entry (h,flag,code) (get_contiguous m x how order) w
         (λ _ _, receiver h x))%I.

  Lemma run_writable entry h flag code x order w :
    mode_value flag Write -> order_value code order -> valid_order order ->
    contiguous_spec entry -∗ receiver h x -∗ runtime w None -∗
    run_effect runtime entry (h,flag,code) (get_contiguous m x Write order) w
      (λ out after, receiver h x ∗
        ⌜match out with
         | Returned y => from_object m x w out after /\
             exists g b, view_at m after y = Some (OpenView g b) /\
               readonly b = false /\ contiguous order (layout b) = true
         | Raised _ => True
         end⌝)%I.
  Proof.
    iIntros (Hwrite Hcode Horder) "#Hapi Hx Hw".
    iPoseProof ("Hapi" $! h flag code x Write order w with "[] Hx Hw") as "Hrun"; first done.
    iApply (run_effect_wand with "Hrun"). iIntros (out after Ha) "$".
    iPureIntro. destruct out; last done. eapply writable_alias. exact Ha.
  Qed.
End Views.

Section Managed.
  Context {W B K T E : Type} `{Countable Id, !ghost_mapG Σ (option Id) unit, !invGS Σ}.
  Variable N : namespace.
  Variable m : view_model W Id B K T E gname.
  Variable loan : buffer B -> iProp Σ.

  Definition storage_claim γ (b : buffer B) :=
    (receipt (Id:=Id) γ ∗ protected (Id:=Id) N γ (loan b))%I.

  (* A runtime that chooses a new group on success can install its
     state and keep the member with the view. The caller receives
     only the one-shot receipt for the exposed group. *)
  Lemma register_external b x :
    loan b ={⊤}=∗ ∃ γ,
      group_state N γ (singleton_group x) (loan b) ∗ member γ x ∗
      (∀ after, ⌜view_at m after x = Some (OpenView γ (complete b)) ∧
                 backing m after γ = Some (External b)⌝ -∗
        after_loan m loan storage_claim (Some b) (Returned x) after).
  Proof.
    iIntros "Hloan". iMod (begin_group N x with "Hloan") as (γ) "([Hs #HI] & Hr & Hx)".
    iModIntro. iExists γ. iFrame "Hx". iSplitL "Hs"; first by iFrame.
    iIntros (after Hafter). iExists γ. iSplit; first done. iFrame "Hr HI".
  Qed.

  Lemma return_external b γ :
    group_state (Id:=Id) N γ idle (loan b) -∗ storage_claim γ b ={⊤}=∗ ▷ loan b.
  Proof. iIntros "Hs [Hr _]". iApply (reclaim with "Hs Hr"). Qed.
End Managed.
