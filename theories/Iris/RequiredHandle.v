From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Text ParseArgs ObjectFormat
  ArgumentSlots GraphArguments RequiredObject FirstSlot.
From SnakeEyes.Iris Require Import Contract Ownership Methods GraphHandles GraphRoots
  CountedGraph Realization CursorState ArgumentSlots GraphArguments RequiredObject.

Section Handle.
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id),
    !ghost_varG Σ (cursor_cell Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable system typ : Id.
  Local Notation parser := (worker γ ρ system typ).
  Local Notation state := (counted γ ρ system typ).
  Local Notation addr := (option gname).
  Local Notation value := (option Id).
  Local Notation words := (cells (handle (O:=Id))).
  Local Notation read_word := (CursorState.read (@inr Z value)).
  Local Notation next := (consume read_word (graph_pin γ) (graph_drop γ)).
  Local Notation owned := (root γ).

  Definition keep_first : binding Σ (Id * text * addr * list addr) value.
  Proof.
    refine {| run := λ a Φ,
      run parser (Format TupleInput (Some a.1.1.1) a.1.1.2, a.1.2 :: a.2)
        (λ r, run (next r) (a.1.2,a.1.1.1) Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (r) "H". by iApply (run_wand with "H Hk").
  Defined.

  Theorem realize_first : realizable keep_first.
  Proof.
    iIntros ([[[t bytes] d] ps] Φ) "H".
    iMod (realize_worker γ ρ system typ (Format TupleInput (Some t) bytes,d :: ps) _
      with "H") as (r) "H".
    by iApply (realize_consume read_word (graph_pin γ) (graph_drop γ) r
      (CursorState.realize_read _) (realize_pin γ) (realize_drop γ) (d,t) Φ with "H").
  Qed.

  Lemma read_present : ⊢ reads_object handle (@Some Id) read_word.
  Proof.
    iIntros (d x) "Hd".
    iApply (read_at (@inr Z value) d (Some x) _ with "Hd"). by iIntros "$".
  Qed.

  Lemma pin_present x : ⊢ pins_object γ ρ system typ Some owned (graph_pin γ) x.
  Proof.
    iIntros (h rs Hlive) "[Hs Hr]".
    iApply (run_pin _ _ _ _ _ Hlive with "Hs"). iIntros "Hs Hx". by iFrame.
  Qed.

  Lemma drop_input t : ⊢ drops_argument γ ρ system typ (graph_drop γ) t.
  Proof.
    iIntros (h rs err) "Ht Hw".
    iApply (counted_drop γ ρ id (reserve γ system typ) h rs err t _ with "Ht Hw").
    by iIntros "$".
  Qed.

  (* The parser receives only the original format bytes. Its
     initialized prefix is then available to the logical load. *)
  Theorem run_slot p h rs t bytes d ps old tail fallback :
    valid TupleInput p bytes (Some t) -> prepared Some p h t old fallback ->
    length (d :: ps) = arity p ->
    let r := receipt system typ p h t in
    let out := chosen system typ p h t fallback in
    owned t -∗ words (d :: ps) (old :: tail) -∗ state h (rs ⊎ {[+ t +]}) None -∗
    run keep_first (t,bytes,d,ps) (λ answer,
      ⌜answer = (encode_result Some None out).1⌝ ∗
      words (d :: ps) (patch Some (old :: tail) (writes r)) ∗
      success_refs owned out ∗ state h (with_return Some rs out) (pending out))%I.
  Proof.
    iIntros (Hvalid Hready Hlen r out) "Ht Hd [Hs Hr]".
    iDestruct (store_closed with "Hs") as %Hclosed.
    iDestruct (root_live with "Hs Ht") as %Hlive.
    have Hfit := decide_fits system typ TupleInput p (Some t) h Hclosed Hlive.
    rewrite -Hlen in Hfit.
    have Hread : inspect system typ h (Format TupleInput (Some t) bytes) = Some r.
    { destruct Hvalid as (Hm & Hkw & _).
      by rewrite /inspect (read_matches p bytes Hm Hkw). }
    iPoseProof (run_counted γ ρ system typ h (rs ⊎ {[+ t +]}) _ (d :: ps) (old :: tail) r
      Hread Hfit with "Hd [$Hs $Hr]") as "H".
    iApply (run_wand with "H"). iIntros (report) "(-> & Hd & Hw)".
    iApply (consume_slot γ ρ system typ handle Some owned read_word (graph_pin γ)
      (graph_drop γ) p h rs t d ps old tail fallback Hready with "[] [] [] Ht Hd Hw").
    - iApply read_present.
    - destruct (chosen system typ p h t fallback); last done. iApply pin_present.
    - iApply drop_input.
  Qed.

  Theorem run_first p h rs t bytes d ps old tail :
    valid TupleInput p bytes (Some t) -> 0 < required p -> length (d :: ps) = arity p ->
    let r := receipt system typ p h t in
    let out := head_result system typ p h t in
    owned t -∗ words (d :: ps) (old :: tail) -∗ state h (rs ⊎ {[+ t +]}) None -∗
    run keep_first (t,bytes,d,ps) (λ answer,
      ⌜answer = (encode_result Some None out).1⌝ ∗
      words (d :: ps) (patch Some (old :: tail) (writes r)) ∗
      success_refs owned out ∗ state h (with_return Some rs out) (pending out))%I.
  Proof.
    intros Hvalid Hfirst Hlen.
    apply (run_slot p h rs t bytes d ps old tail t Hvalid); last done.
    by apply required_prepared.
  Qed.
End Handle.
