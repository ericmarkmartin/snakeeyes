From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace PathConversion
  PathGraph PathCodec PathCases.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership GraphBootstrap
  GraphAnswer GraphEdit Realization RootedOperation PathConversion PathDispatch
  PathSlot PathCell PathGraph.

(* The root for a captured callable is internal. The caller retains its
   original receiver and acquires one root for a successful result. *)
Section Calls.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation state := (edit_state γ heap η).
  Local Notation hold := (root γ).
  Definition resolve := resolve_entry model state (core γ η).

  Lemma resolve_ok : ⊢ rooted_operation state hold (PathConversion.resolve model) resolve.
  Proof. iApply implement_resolve. iApply services_ok. Qed.

  Lemma resolve_available : realizable resolve.
  Proof. exact (realize_resolve model state (core γ η) (core_available γ η)). Qed.

  Lemma run_exact w out w' :
    effect_at (PathConversion.resolve model receiver) w out w' ->
    hold receiver -∗ state w None -∗
    run resolve receiver (λ r, ⌜r = out⌝ ∗ hold receiver ∗ success_refs hold out ∗
      state w' (pending out)).
  Proof.
    iIntros (Hres) "Hx Hw". iPoseProof resolve_ok as "#Hcall".
    iApply (run_wand with "(Hcall Hx Hw)").
    iIntros (r) "H". iDestruct "H" as (after H) "([Hx Hy] & Hw)".
    apply Hres in H as [-> ->]. by iFrame.
  Qed.

  Theorem run_first k :
    hold receiver -∗ state (start k) None -∗
    run resolve receiver (λ r, ⌜r = answer k⌝ ∗ hold receiver ∗ success_refs hold (answer k) ∗
      state (reached k) (pending (answer k))).
  Proof. by apply run_exact, first_call. Qed.

  Theorem run_next w :
    swapped w = true ->
    hold receiver -∗ state w None -∗
    run resolve receiver (λ r, ⌜r = Returned new_text⌝ ∗ hold receiver ∗ hold new_text ∗
      state (next w) None).
  Proof. intros H. exact (run_exact _ _ _ (next_call w H)). Qed.
End Calls.

Section Slots.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat), !ghost_varG Σ (option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation state := (edit_state γ heap η).
  Local Notation hold := (root γ).
  Local Notation result := PathCases.output.
  Definition convert kind := entry model state (core γ η) kind (codec γ η kind).

  Theorem convert_ok kind :
    ⊢ converter_spec model state (argument hold) None cell (own hold pointer) cleared kind
      (convert kind).
  Proof.
    iApply entry_ok; [apply authorized|iApply services_ok|iApply codec_ok].
  Qed.

  Lemma convert_available kind : realizable (convert kind).
  Proof.
    exact (entry_available model state (core γ η) kind (codec γ η kind)
      (core_available γ η) (realize_answer γ heap η (λ a : nat * Text.text, work kind a.2))).
  Qed.

  (* On failure the caller gets exactly the previous slot value. On
     success a separate null-argument call can consume the result. *)
  Theorem run_slot kind k p old :
    hold receiver -∗ cell p old -∗ state (start k) None -∗
    run (convert kind) (Some receiver,p) (λ code,
      ⌜code = reply (result kind k)⌝ ∗ hold receiver ∗
      match result kind k with
      | Raised e => cell p old ∗ state (finished kind k) (Some e)
      | Returned y => ⌜accepted model kind (finished kind k) y⌝ ∗
          run (convert kind) (None,p) (λ code,
            ⌜code = Cleaned⌝ ∗ cleared p ∗ state (free y None (finished kind k)) None)
      end).
  Proof.
    iIntros "Hx Hp Hw". iPoseProof (convert_ok kind) as "#Hspec".
    iPoseProof (run_convert_cleanup model state (argument hold) None cell
      (own hold pointer) cleared kind (convert kind) (Some receiver) p old receiver (start k)
      with "Hspec [Hx] Hp Hw") as "H"; first by iFrame.
    iApply (run_wand with "H"). iIntros (code) "([_ Hx] & H)".
    iDestruct "H" as (out after [-> Hstep]) "H".
    apply (converted_call kind k) in Hstep as [-> ->]. iFrame.
    iSplit; first done. destruct (result kind k) as [y|e]; last done.
    iDestruct "H" as "[$ H]". iApply (run_wand with "H").
    iIntros (cleanup) "($ & $ & H)". iDestruct "H" as (last H) "Hw".
    change (last = free y None (finished kind k)) in H. by subst.
  Qed.
End Slots.

Section Fresh.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.

  Lemma start_scene k :
    ⊢ |==> ∃ γ η, root γ receiver ∗ edit_state γ heap η (start k) None.
  Proof.
    iMod (bootstrap_graph (heap (start k)) {[+ receiver +]} (closed _))
      as (γ) "(Hs & _ & Hx)".
    { intros x H. apply gmultiset_elem_of_singleton in H as ->.
      apply constant_live. by left. }
    iEval (rewrite big_sepMS_singleton) in "Hx".
    iMod (ghost_var_alloc (start k,@None nat)) as (η) "Hv".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  (* Both references survive the second lookup, independently of the
     descriptor that produced them. The receiver itself was borrowed. *)
  Theorem distinct_paths :
    ⊢ |==> ∃ γ η, root γ receiver ∗ root γ escaped_text ∗ root γ new_text ∗
      edit_state γ heap η (next (reached StringResult)) None.
  Proof.
    iMod (start_scene StringResult) as (γ η) "[Hx Hw]".
    iPoseProof (run_first γ η StringResult with "Hx Hw") as "H".
    iMod (resolve_available γ η _ _ with "H") as (r) "(_ & Hx & Hold & Hw)".
    iPoseProof (run_next γ η (reached StringResult) eq_refl with "Hx Hw") as "H".
    iMod (resolve_available γ η _ _ with "H") as (r') "(_ & Hx & Hnew & Hw)".
    iModIntro. iExists γ,η. by iFrame.
  Qed.

  Context `{!ghost_varG Σ (option nat)}.
  Theorem converted_scene kind k old :
    ⊢ |==> ∃ γ η p, root γ receiver ∗
      match PathCases.output kind k with
      | Raised e => cell p old ∗ edit_state γ heap η (finished kind k) (Some e)
      | Returned y => ⌜accepted model kind (finished kind k) y⌝ ∗ cleared p ∗
          edit_state γ heap η (free y None (finished kind k)) None
      end.
  Proof.
    iMod (start_scene k) as (γ η) "[Hx Hw]".
    iMod (ghost_var_alloc old) as (p) "Hp".
    iPoseProof (run_slot γ η kind k p old with "Hx Hp Hw") as "H".
    iMod (convert_available γ η kind _ _ with "H") as (code) "(_ & Hx & H)".
    destruct (PathCases.output kind k) as [y|e].
    - iDestruct "H" as "[%Hy H]".
      iMod (convert_available γ η kind _ _ with "H") as (cleanup) "(_ & Hp & Hw)".
      iModIntro. iExists γ,η,p. by iFrame.
    - iModIntro. iExists γ,η,p. by iFrame.
  Qed.
End Fresh.
