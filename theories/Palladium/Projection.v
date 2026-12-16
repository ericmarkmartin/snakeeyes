From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Items Shares ReturnObject ReturnResources ReturnTyping ReturnCalls.

(* A read can use a fraction in any local. The loan ends before
   control transfers, so both continuations recover the entire
   environment. A successful projection additionally owns one root
   for the selected occurrence, including when identities coincide. *)
Section Projection.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation world := (sequence_state Id).
  Local Notation view := (share γ η).
  Local Notation loan := (row_loan γ η).
  Local Notation env := (environment Σ world Id).
  Implicit Types (x y : Id) (q : Qp) (header : sequence_header Id)
    (family : array_kind) (items : list Id) (Γ : env).

  Lemma local_loan Γ i x q header family items slot :
    Γ !! i = Some (x,view q header family items slot) ->
    loan Γ x q header family items.
  Proof.
    intros Hi w. rewrite /evidence. iIntros "H".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hi with "H") as "[[$ %Hslot] Hclose]".
    iIntros "Hpub". iApply "Hclose". by iFrame.
  Qed.

  Lemma loan_under Γ x q header family items y R :
    loan Γ x q header family items ->
    loan ((y,R)::Γ) x q header family items.
  Proof.
    intros Hloan w. rewrite /evidence big_sepL_cons. iIntros "[Hy HΓ]".
    iDestruct (Hloan w with "HΓ") as "[$ Hclose]". iIntros "Hpub".
    iFrame "Hy". by iApply "Hclose".
  Qed.

  Context {Slot F : Type} `{!ghost_varG Σ (machine_state world Id)}.
  Variable m : runtime_model world Id Slot F.
  Variable fault : Id.
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation locals y Γ := ((y,unknown)::Γ).
  Local Notation check δ := (typed_regs m γ δ objects aux).

  Lemma bind_projection δ Γ zs i x q header family items n next Q :
    read_payload m n = item_action fault n ->
    names Γ !! i = Some x -> loan Γ x q header family items ->
    (at_index items n = None -> ∀ w, evidence Γ w -∗ Q w (Raised fault)) ->
    (∀ y, at_index items n = Some y -> check δ (locals y Γ) zs next Q) ->
    check δ Γ zs (BindItem i n next) Q.
  Proof.
    intros Hread Hi Hloan Hmiss Hnext.
    eapply TyBindItem with (x := x) (D := λ y, locals y Γ) (P := λ y, at_index items n = Some y);
      [done| |done|done].
    rewrite Hread. by apply (projection (maximum m) fault γ η δ Γ x q header family items n Q).
  Qed.

  Context `{!ghost_varG Σ (machine_state (result_world world Id) Id)}.
  Local Notation return_check δ := (object_typed m γ δ objects aux).

  Lemma return_projection δ Γ zs i x q header family items n next Q :
    read_payload m n = item_action fault n ->
    names Γ !! i = Some x -> loan Γ x q header family items ->
    (at_index items n = None -> ∀ w, evidence Γ w -∗ Q w (Raised fault)) ->
    (∀ y, at_index items n = Some y -> return_check δ (locals y Γ) zs next Q) ->
    return_check δ Γ zs (BindItem i n next) Q.
  Proof.
    intros Hread Hi Hloan Hmiss Hnext.
    eapply return_item with (x := x) (D := λ y, locals y Γ) (P := λ y, at_index items n = Some y);
      [done| |done|done].
    intros token. rewrite Hread.
    by apply (projection (maximum m) fault γ η token Γ x q header family items n (on_raise Q)).
  Qed.
End Projection.
