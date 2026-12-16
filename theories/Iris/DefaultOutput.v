From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Text Effects Tracing ParseArgs
  ArgumentSlots GraphArguments RequiredObject FirstSlot DefaultOutput.
From SnakeEyes.Iris Require Import Contract Ownership Methods GraphHandles CountedGraph
  Realization CursorState ArgumentSlots GraphArguments RequiredHandle.

Section Initialize.
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id),
    !ghost_varG Σ (cursor_cell Id)}.
  Variable γ : object_names.
  Variable ρ : gname.
  Variable system typ : Id.
  Local Notation state := (counted γ ρ system typ).
  Local Notation next := (keep_first γ ρ system typ).
  Local Notation addr := (option gname).
  Local Notation value := (option Id).
  Local Notation words := (cells (handle (O:=Id))).

  Definition initialize_first : binding Σ (Id * text * addr * list addr) value.
  Proof.
    refine {| run := λ a Φ,
      run CursorState.store (a.1.2,inr (Some a.1.1.1)) (λ _, run next a Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (_) "H". by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_initialized : realizable initialize_first.
  Proof.
    iIntros (a Φ) "H".
    iMod (realize_store (a.1.2,inr (Some a.1.1.1)) _ with "H") as (_) "H".
    by iApply (realize_first γ ρ system typ a Φ with "H").
  Qed.

  (* The old word is unconstrained. The acquired reference on an
     omitted first argument is justified solely by the input root. *)
  Theorem run_initialized p h rs t bytes d ps old tail :
    valid TupleInput p bytes (Some t) -> length (d :: ps) = arity p ->
    let r := receipt system typ p h t in
    let out := chosen system typ p h t t in
    root γ t -∗ handle d old -∗ words ps tail -∗ state h (rs ⊎ {[+ t +]}) None -∗
    run initialize_first (t,bytes,d,ps) (λ answer,
      ⌜answer = (encode_result Some None out).1⌝ ∗
      words (d :: ps) (patch Some (Some t :: tail) (writes r)) ∗
      success_refs (root γ) out ∗ state h (with_return Some rs out) (pending out))%I.
  Proof.
    iIntros (Hp Hlen r out) "Ht Hd Htail [Hs Hr]".
    iDestruct (root_live with "Hs Ht") as %Hlive.
    iApply (store_at d (inr old) (inr (Some t)) _ with "Hd").
    iIntros "Hd".
    iApply (run_slot γ ρ system typ p h rs t bytes d ps (Some t) tail t Hp
      (self_prepared _ _ _ _ Hlive) Hlen with "Ht [Hd Htail] [$Hs $Hr]").
    by iFrame.
  Qed.

  Theorem run_optional h rs t bytes d e a b :
    matches two_optional bytes ->
    let out := reply system typ h t in
    root γ t -∗ handle d a -∗ handle e b -∗ state h (rs ⊎ {[+ t +]}) None -∗
    run initialize_first (t,bytes,d,[e]) (λ answer,
      ⌜answer = (encode_result Some None out).1⌝ ∗
      handle d (first_bytes system typ Some h t) ∗ handle e (second_bytes Some h t b) ∗
      success_refs (root γ) out ∗ state h (with_return Some rs out) (pending out))%I.
  Proof.
    iIntros (Hm out) "Ht Hd He Hw".
    iPoseProof (run_initialized two_optional h rs t bytes d [e] a [b] (valid_optional _ _ Hm)
      eq_refl with "Ht Hd [He] Hw") as "H"; first by iFrame.
    iApply (run_wand with "H"). iIntros (answer) "H".
    rewrite reply_chosen patched. iDestruct "H" as "($ & ($ & $ & _) & $ & $)".
  Qed.
End Initialize.
