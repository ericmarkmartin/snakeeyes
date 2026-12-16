From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Text Indexed TupleView GraphTuple
  ParseArgs ObjectFormat ArgumentSlots GraphArguments ArgumentChoice.
From SnakeEyes.Iris Require Import Contract Ownership Argument Reference OptionalObject GraphRead
  GraphHandles GraphIndicator GraphRoots CountedGraph Realization RealizeEffects
  ParseArgs CursorState ArgumentSlots Positional GraphArguments.

Section Hold.
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id),
    !ghost_varG Σ (cursor_cell Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable system typ : Id.
  Local Notation address := (option gname).
  Local Notation word := (option Id).
  Local Notation input := (Id * text * address)%type.
  Local Notation parse := (parse_entry γ η system typ TupleInput).
  Local Notation current := (counted γ η system typ).
  Local Notation inspect_args := (inspect system typ).
  Local Notation read_word := (CursorState.read (@inr Z word)).

  Definition body : binding Σ input word.
  Proof.
    refine {| run := λ a Φ, run parse (Some a.1.1,a.1.2,tt,[a.2]) (λ r,
      match status r with
      | Returned _ => run read_word a.2 (λ v, run (graph_pin γ) v Φ)
      | Raised _ => Φ None
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (r) "H".
    destruct (status r); last by iApply "Hk".
    iApply (run_wand with "H"). iIntros (v) "H". by iApply (run_wand with "H Hk").
  Defined.

  Definition hold (allow_empty : bool) : binding Σ input word.
  Proof.
    refine {| run := λ a Φ, if allow_empty then
      run store_word (a.2,Some a.1.1) (λ _, run body a Φ)
      else run body a Φ |}.
    iIntros (a Φ Ψ) "H Hk". destruct allow_empty; last by iApply (run_wand with "H Hk").
    iApply (run_wand with "H"). iIntros (_) "H". by iApply (run_wand with "H Hk").
  Defined.

  Lemma body_real : realizable body.
  Proof.
    iIntros ([[t bytes] p] Φ) "H".
    iMod (realize_parse γ η system typ TupleInput (Some t,bytes,tt,[p]) _ with "H") as (r) "H".
    destruct (status r); last by iExists None.
    iMod (CursorState.realize_read (@inr Z word) p _ with "H") as (v) "H".
    by iApply realize_pin.
  Qed.
  Lemma hold_real a : realizable (hold a).
  Proof.
    destruct a; last exact body_real.
    iIntros (input Φ) "H".
    iMod (realize_word (input.2,Some input.1.1) _ with "H") as (_) "H". by iApply body_real.
  Qed.

  Variable allow_empty : bool.
  Variable t : Id.
  Variable bytes : text.
  Variable p : address.
  Variable old : word.
  Local Notation fmt := (shape allow_empty).
  Local Notation dest := (initial allow_empty t old).
  Local Notation expected := (answer system typ allow_empty t).
  Local Notation report_at := (decision system typ allow_empty t).

  Definition held h rs (v : word) : iProp Σ :=
    (⌜v = (encode_result Some None (expected h)).1⌝ ∗
      handle p (result_word system typ allow_empty t h old) ∗
      indicator_root γ id v ∗
      current h (with_return Some rs (expected h)) (pending (expected h)))%I.

  Lemma run_body h rs :
    matches fmt bytes -> root γ t -∗ handle p dest -∗ current h rs None -∗
    run body (t,bytes,p) (λ v, root γ t ∗ held h rs v)%I.
  Proof.
    iIntros (Hfmt) "Ht Hp Hw".
    iAssert (⌜heap_closed h ∧ live h t⌝)%I as %[Hclosed Ht].
    { iDestruct "Hw" as "[Hs _]". iSplit.
      - by iApply (store_closed with "Hs").
      - by iApply (root_live with "Hs Ht"). }
    destruct (parse_answer system typ TupleInput fmt (Some t) bytes h
      (valid_shape _ _ _ Hfmt) Hclosed Ht) as (r & Hr & Hfits & Hstep).
    have Heq := proj2 (Hstep r h) (conj eq_refl eq_refl).
    apply (decision_exact system typ allow_empty t) in Heq as [-> _].
    rewrite one_output in Hfits.
    iPoseProof (run_counted γ η system typ h rs (Format TupleInput (Some t) bytes)
      [p] [dest] (report_at h) Hr Hfits with "[Hp] Hw") as "H"; first by iFrame.
    iApply (run_wand with "H"). iIntros (out) "(-> & Hs & Hw)".
    iEval (rewrite patch_choice) in "Hs". iDestruct "Hs" as "[Hp _]".
    have Hstatus : status (report_at h) =
      match expected h with Returned _ => Returned tt | Raised e => Raised e end.
    { unfold answer, selected. destruct (status (report_at h)) as [[]|e]; last done.
      by destruct (writes (report_at h)) as [|[x|] xs]. }
    rewrite /held /result_word Hstatus. destruct (expected h) as [x|e] eqn:Hx.
    - iApply (read_at (@inr Z word) p (Some x) _ with "Hp"). iIntros "Hp".
      iDestruct "Hw" as "(Hg & He & Hreserve)".
      iApply (run_pin γ h rs x _ (choice_live system typ allow_empty t h x Hclosed Ht Hx)
        with "Hg").
      iIntros "Hg Hx". by iFrame.
    - by iFrame.
  Qed.

  Theorem run_hold h rs :
    matches fmt bytes -> root γ t -∗ handle p old -∗ current h rs None -∗
    run (hold allow_empty) (t,bytes,p) (λ v, root γ t ∗ held h rs v)%I.
  Proof.
    iIntros (Hfmt) "Ht Hp Hw".
    iAssert (handle p dest -∗ run body (t,bytes,p) (λ v, root γ t ∗ held h rs v))%I
      with "[Ht Hw]" as "H".
    { iIntros "Hp". by iApply (run_body h rs Hfmt with "Ht Hp Hw"). }
    destruct allow_empty; last by iApply "H".
    iApply (store_at p (inr old) (inr (Some t)) _ with "Hp"). by iIntros "Hp"; iApply "H".
  Qed.

  (* Discharge the original loan with a separate drop operation. If
     the returned identity is t, its newly acquired root survives. *)
  Theorem run_hold_drop h rs :
    matches fmt bytes -> root γ t -∗ handle p old -∗ current h (rs ⊎ {[+ t +]}) None -∗
    run (hold allow_empty) (t,bytes,p)
      (λ v, run (graph_drop γ) (Some t) (λ _, held h rs v)).
  Proof.
    iIntros (Hm) "Ht Hp Hw".
    iPoseProof (run_hold h (rs ⊎ {[+ t +]}) Hm with "Ht Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "[Ht H]".
    iDestruct "H" as "(%Hv & Hp & Hx & Hw)".
    iEval (rewrite return_swap) in "Hw".
    iApply (counted_drop γ η id (reserve γ system typ) h _ _ t _ with "Ht Hw").
    iIntros "Hw". by iFrame.
  Qed.

  Corollary execute_hold h rs :
    matches fmt bytes -> root γ t -∗ handle p old -∗ current h (rs ⊎ {[+ t +]}) None ==∗
    held h rs (encode_result Some None (expected h)).1.
  Proof.
    iIntros (Hm) "Ht Hp Hw".
    iPoseProof (run_hold_drop h rs Hm with "Ht Hp Hw") as "H".
    iMod (hold_real allow_empty (t,bytes,p) _ with "H") as (v) "H".
    iMod (realize_drop γ (Some t) _ with "H") as (_) "H".
    iDestruct "H" as "(-> & H)". by iFrame.
  Qed.
End Hold.
