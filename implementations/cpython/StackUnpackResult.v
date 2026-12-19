From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects DictWalk Memory
  VectorArguments VectorCall PackedArguments.
From SnakeEyes.CAPI Require Import Reference Ternary.
From SnakeEyes.CPython Require Import VectorDictFrame KeywordArray KeywordRelease
  StackFreeMemory StackUnpackFrame StackUnpackExit StackUnpackDisposal.

Local Open Scope Z_scope.

Section Result.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable walk : walk_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable release : Id -> option E -> W -> W -> Prop.
  Variable dict : dict_symbols.
  Variable prepare : effect W (expanded_args Id) E.

  Definition su_fail w := (∃ err after, ⌜prepare w (Raised err) after⌝ ∗
    runtime after (Some err))%I.

  Definition su_result slot v xs kws w (R : iProp Σ) (ret : val) :=
    (R ∗ (
      (∃ err after, ⌜ret = val_of_loc NULL_loc ∧ prepare w (Raised err) after⌝ ∗
        slot ↦|void*| ∗ runtime after (Some err)) ∨
      (∃ array names q bytes key after,
        let arg := (key, VectorArgs xs kws) in
        ⌜ret = val_of_loc array ∧ prepare w (Returned arg) after ∧
          expanded_ready m after arg ∧ (q ≤ 1)%Qp⌝ ∗
        loc_in_bounds array 0 ∗ slot ↦ val_of_loc names ∗
        kw_array receiver address array names q bytes arg ∗
        kw_dispose runtime receiver address release dict array names q bytes arg v ∗
        runtime after None)))%I.

  Lemma su_null slot v xs kws w R :
    slot ↦|void*| -∗ R -∗ su_fail w -∗ su_result slot v xs kws w R (val_of_loc NULL_loc).
  Proof.
    iIntros "Hslot $ Hfail". iDestruct "Hfail" as (err after Hfail) "Hw".
    iLeft. iExists err, after. by iFrame.
  Qed.

  (* The exception is pending before any scratch references are dropped.
     The final world records the whole cleanup, including reentry. *)
  Definition su_checked e t obj (ok : bool) w mid arg :=
    (if ok then ⌜prepare w (Returned arg) mid ∧ expanded_ready m mid arg⌝%I
     else (runtime mid None -∗ su_reject e t (∃ err pending,
       ⌜keyword_error walk obj mid err pending ∧
         ∀ after, drop_expanded release arg (Some err) pending after ->
           prepare w (Raised err) after⌝ ∗ runtime pending (Some err)))%I).

  Theorem su_deliver e t obj ok slot v xs kws w mid key array bytes R :
    let arg := (key, VectorArgs xs kws) in
    val_to_Z v i64 = Some (Z.of_nat (length xs)) ->
    Z.of_nat (length (vector_values arg.2)) ≤ max_int i64 ->
    loc_in_bounds array 0 -∗ slot ↦|void*| -∗ R -∗
    kw_array receiver address array (address key) 1 bytes arg -∗
    sf_loan token array 1 (address <$> vector_values arg.2) -∗
    su_disposal runtime receiver address token release dict arg -∗
    su_checked e t obj ok w mid arg -∗ runtime mid None -∗
    su_outcome dict e t slot array (address key) (length xs) ok (su_result slot v xs kws w R).
  Proof.
    intros arg Hv Hlen. iIntros "#Harray Hslot HR Hargs Hloan Hfree Hcheck Hw".
    destruct ok.
    - iDestruct "Hcheck" as %[Hp Hready].
      iSplitL "Hslot"; first done. iIntros "Hslot".
      iFrame "HR". iRight. iExists array, (address key), 1%Qp, bytes, key, mid.
      iSplit; first by iPureIntro; split; [done|split; [done|split; [done|reflexivity]]].
      iFrame "Harray Hslot Hargs Hw". by iApply ("Hfree" with "[] [] Hloan").
    - iDestruct ("Hcheck" with "Hw") as (exc) "[Hfields Hset]". iExists exc. iFrame "Hfields".
      iIntros "Hfields". iApply (wp_wand with "(Hset Hfields)").
      iIntros (r) "Hpending".
      iDestruct "Hpending" as (err last [_ Hafter]) "Hw".
      iIntros (u Hu).
      iPoseProof ("Hfree" $! array bytes u with "[] [] Hloan") as "Hdispose"; try done.
      iApply (wp_wand with "(Hdispose Hargs Hw)"). iIntros (ignored) "Hdone".
      iDestruct "Hdone" as (after Hdrop) "Hw".
      iApply (su_null with "Hslot HR"). iExists err, after. iFrame. by iPureIntro; apply Hafter.
  Qed.
End Result.
