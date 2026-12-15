From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Operators OperatorDispatch OperatorSlots.
From SnakeEyes.Iris Require Import Contract Effects Methods Operators OperatorDispatch.

Section Sequence.
  Context {Σ : gFunctors} {W H O S E : Type} `{EqDecision S}.
  Variable slots : arithmetic_slots W O S E.
  Variable request : binary_request.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable ready : O * O -> W -> Prop.
  Local Notation result := (api_result O E).
  Local Notation op := (binding Σ (H * H) result).
  Local Notation route := (sequence_at slots request).
  Local Notation loan := (binary_loans receiver).

  Definition sequence_read_spec (read : binding Σ (H * H) (sequence_route S)) : iProp Σ :=
    (□ ∀ arg x y w, ⌜ready (x,y) w⌝ -∗ loan arg (x,y) -∗ runtime w None -∗
      run read arg (λ choice, ⌜choice = route x y w⌝ ∗ loan arg (x,y) ∗ runtime w None))%I.

  Definition route_selected choice xy w :=
    ready xy w /\ route xy.1 xy.2 w = choice.

  Definition sequence_concat_spec (concat : S -> op) : iProp Σ :=
    (□ ∀ s, operator_entry_spec runtime loan hold (route_selected (ConcatenateWith s))
      (λ xy, call_concat slots s xy.1 xy.2) (concat s))%I.
  Definition sequence_error_spec (reject : op) : iProp Σ :=
    operator_entry_spec runtime loan hold (route_selected NoSequence)
      (λ xy, no_operator slots request xy.1 xy.2) reject.

  (* The count callback may replace the type's slot. The handler that
     runs is the one selected before conversion, in the world after it. *)
  Definition repeat_selected_at s seq count w :=
    route_selected (RepeatWith false s) (seq,count) w \/
    route_selected (RepeatWith true s) (count,seq) w.

  Definition sequence_repeat_spec (repeat : S -> H -> binding Σ Z result) : iProp Σ :=
    (□ ∀ s p seq count w n mid, ⌜repeat_selected_at s seq count w⌝ -∗
      ⌜repeat_count slots count w (Returned n) mid⌝ -∗
      receiver p seq -∗ runtime mid None -∗
      run_effect runtime (repeat s p) n (call_repeat slots s seq n) mid
        (λ out _, receiver p seq ∗ success_refs hold out))%I.

  Variable convert : binding Σ H (api_result Z E).
  Variable repeat : S -> H -> binding Σ Z result.

  Lemma run_sequence_repeat p q seq count w s :
    repeat_selected_at s seq count w ->
    unary_spec runtime receiver (repeat_count slots) convert -∗
    sequence_repeat_spec repeat -∗
    receiver p seq -∗ receiver q count -∗ runtime w None -∗
    run_effect runtime (chain_binding convert (repeat s p)) q
      (chain (repeat_count slots count) (call_repeat slots s seq)) w
      (λ out _, loan (p,q) (seq,count) ∗ success_refs hold out)%I.
  Proof.
    iIntros (Hselected) "#Hcount #Hrepeat Hp Hq Hw".
    iAssert (run_effect runtime convert q (repeat_count slots count) w
      (λ _ _, receiver p seq ∗ receiver q count)%I) with "[Hp Hq Hw]" as "Hstep".
    { iApply (run_effect_frame _ _ _ _ _ (λ _ _, receiver q count) with "Hp (Hcount Hq Hw)"). }
    iApply (run_chain with "Hstep []").
    - iIntros (e after _) "Harg". by iFrame.
    - iIntros (n mid Hstep) "[Hp Hq] Hw".
      iPoseProof ("Hrepeat" $! s p seq count w n mid with "[//] [//] Hp Hw") as "H".
      iApply (run_effect_wand with "H").
      iIntros (out after _) "[Hp Hv]". by iFrame.
  Qed.

  Variable concat : S -> op.
  Variable reject : op.

  Definition repeat_binding (reverse : bool) (s : S) : op.
  Proof.
    refine {| run := λ arg Φ, if reverse
      then run (chain_binding convert (repeat s arg.2)) arg.1 Φ
      else run (chain_binding convert (repeat s arg.1)) arg.2 Φ |}.
    intros arg Φ Ψ. destruct reverse; apply run_wand.
  Defined.

  Definition selected_sequence choice :=
    match choice with
    | ConcatenateWith s => concat s
    | RepeatWith reverse s => repeat_binding reverse s
    | NoSequence => reject
    end.

  Lemma implement_sequence choice :
    unary_spec runtime receiver (repeat_count slots) convert -∗
    sequence_repeat_spec repeat -∗ sequence_concat_spec concat -∗ sequence_error_spec reject -∗
    operator_entry_spec runtime loan hold (route_selected choice)
      (λ xy, run_sequence slots request choice xy.1 xy.2) (selected_sequence choice).
  Proof.
    iIntros "#Hcount #Hrepeat #Hconcat #Hreject".
    destruct choice as [s|[|] s|]; [by iApply "Hconcat"| | |done].
    - iIntros "!>" ([p q] [x y] w Hselected) "[Hp Hq] Hw".
      iPoseProof (run_sequence_repeat q p y x w s (or_intror Hselected)
        with "Hcount Hrepeat Hq Hp Hw") as "H".
      iApply (run_effect_wand with "H"). iIntros (out after _) "[[Hq Hp] Hv]". by iFrame.
    - iIntros "!>" ([p q] [x y] w Hselected) "[Hp Hq] Hw".
      iApply (run_sequence_repeat p q x y w s (or_introl Hselected)
        with "Hcount Hrepeat Hp Hq Hw").
  Qed.

  Definition sequence_binding (read : binding Σ (H * H) (sequence_route S)) : op.
  Proof.
    refine {| run := λ arg Φ, run read arg (λ choice, run (selected_sequence choice) arg Φ) |}.
    iIntros (arg Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (choice) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_fallback read :
    sequence_read_spec read -∗ unary_spec runtime receiver (repeat_count slots) convert -∗
    sequence_repeat_spec repeat -∗ sequence_concat_spec concat -∗ sequence_error_spec reject -∗
    operator_entry_spec runtime loan hold ready (binary_finish (slot_operators slots) request)
      (sequence_binding read).
  Proof.
    iIntros "#Hread #Hcount #Hrepeat #Hconcat #Hreject !>" (arg [x y] w Hready) "Harg Hw".
    iApply (run_wand read with "(Hread [//] Harg Hw)").
    iIntros (choice) "(-> & Harg & Hw)".
    iPoseProof (implement_sequence (route x y w) with "Hcount Hrepeat Hconcat Hreject") as "#Hrun".
    iApply (run_wand with "(Hrun [] Harg Hw)"); first by iPureIntro; split.
    iIntros (out) "H". iDestruct "H" as (after Hcall) "[Hout Hw]".
    iExists after. iFrame. iPureIntro. by apply sequence_exact.
  Qed.
End Sequence.
