From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Constants.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import Fields TruthOps.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition constant_order :=
  [CNone; CFalse; CTrue; CEllipsis; CNotImplemented; CZero; COne; CEmptyStr; CEmptyBytes; CEmptyTuple].

Lemma constant_lookup n :
  0 <= n -> constant_of_id n = constant_order !! Z.to_nat n.
Proof.
  intros Hn. destruct (decide (n < 10)) as [Hin|Hout].
  - have Hcases : n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/
        n = 5 \/ n = 6 \/ n = 7 \/ n = 8 \/ n = 9 by lia.
    by repeat destruct Hcases as [->|Hcases]; try subst n.
  - rewrite lookup_ge_None_2; last by change (10 <= Z.to_nat n)%nat; lia.
    rewrite /constant_of_id. by destruct n as [|p|p]; repeat
      match goal with p : positive |- _ => destruct p; try done; try lia end.
Qed.

Definition constant_blocks fn (a : loc) :=
  subst_stmt [("constant_id", val_of_loc a)] <$> f_code fn.

Definition constant_test (a : loc) :=
  ((UnOp (CastOp (IntOp size_t)) (IntOp u32) (use{IntOp u32} (Val a)))
    <{IntOp size_t, IntOp size_t, i32}
       ((i2v (mk_array_layout void* 10).(ly_size) size_t)
         /{IntOp size_t, IntOp size_t} (i2v (void*).(ly_size) size_t)))%E.

Definition constant_expr (table a : loc) :=
  (use{PtrOp} ((Val table) at_offset{void*, PtrOp, IntOp u32} (use{IntOp u32} (Val a))))%E.

Section Table.
  Context `{!refinedcG Σ}.

  Lemma wp_constant_frame fn api v n (Φ : val -> iProp Σ) :
    f_args fn = [("constant_id", it_layout u32)] ->
    f_local_vars fn = [] -> f_init fn = "#0" -> val_to_Z v u32 = Some n ->
    fntbl_entry api fn -∗
    (∀ a, ⌜has_layout_loc a (it_layout u32)⌝ -∗ a ↦ v -∗
      WPs Goto "#0" {{ constant_blocks fn a, λ r, a ↦|it_layout u32| ∗ Φ r }}) -∗
    WP Call (Val api) [Val v] {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [v] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. constructor; [exact (val_to_Z_length _ _ _ Hv)|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]".
      iExists (λ r, (a ↦|it_layout u32| ∗ Φ r)%I). iSplitL.
      + by iApply ("Hbody" with "[] Ha").
      + iIntros (r) "[Ha HΦ]". by iFrame.
  Qed.

  Lemma wp_constant_test a v n (Φ : val -> iProp Σ) :
    has_layout_loc a (it_layout u32) -> val_to_Z v u32 = Some n ->
    a ↦ v -∗ (a ↦ v -∗ Φ (i2v (bool_to_Z (bool_decide (n < 10))) i32)) -∗
    WP constant_test a {{ Φ }}.
  Proof.
    iIntros (Ha Hv) "Ha HΦ".
    have Hn : 0 <= n <= 4294967295 by apply (val_to_Z_in_range v u32).
    rewrite /constant_test. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha". wp_bind.
    iApply (wp_integer_cast _ _ n); first done.
    { change (0 <= n <= 18446744073709551615). lia. }
    iIntros (r Hr). wp_bind.
    iApply (wp_int_arithop _ _ _ _ 80 8 10); [done|done|done|done|].
    iIntros (s Hs). iNext. have H10 := val_to_of_Z _ _ _ _ Hs.
    iApply (wp_order _ _ size_t n 10 false); [done|done|].
    iNext. by iApply "HΦ".
  Qed.

  Definition constant_slot table n p : iProp Σ :=
    (let cell := table offset{void*}ₗ n in
      ⌜has_layout_loc cell void*⌝ ∗ ∃ q, cell ↦{q} val_of_loc p)%I.

  Lemma wp_constant_slot table a v n p :
    has_layout_loc a (it_layout u32) -> val_to_Z v u32 = Some n -> n < 10 ->
    loc_in_bounds table 80 -∗ reads_ptr (a ↦ v ∗ constant_slot table n p)
      (constant_expr table a) p.
  Proof.
    intros Ha Hv Hin.
    have Hn : 0 <= n <= 4294967295 by apply (val_to_Z_in_range v u32).
    iIntros "#Htable !>" (Φ) "[Ha [%Hlayout Hslot]] HΦ".
    iDestruct "Hslot" as (q) "Hslot".
    iAssert (loc_in_bounds (table offset{void*}ₗ n) 0) as "#Hcell".
    { iApply (loc_in_bounds_offset with "Htable"); first done.
      - change (table.2 <= table.2 + 8 * n). lia.
      - change (table.2 + 8 * n + 0 <= table.2 + 80). lia. }
    rewrite /constant_expr. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    wp_bind. iApply (wp_ptr_offset with "Hcell"); [apply val_to_of_loc|done|]. iNext.
    iApply (wp_deref with "Hslot"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hslot". rewrite mem_cast_id_loc.
    iApply ("HΦ" with "[$Ha Hslot]"). iSplit; first done. by iExists q.
  Qed.
End Table.
