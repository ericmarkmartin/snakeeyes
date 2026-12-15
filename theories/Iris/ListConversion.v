From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects IteratorAcquisition ListConversion.
From SnakeEyes.Iris Require Import Contract Effects Methods RootedOperation ExceptionFilter
  LengthConversion IteratorAcquisition Realization RealizeEffects.

Record conversion_entries (Σ : gFunctors) (O E : Type) := Entries {
  acquire : binding Σ O (api_result O E);
  classify : binding Σ E bool;
  populate : binding Σ O (api_result O E);
  release : binding Σ O unit
}.
Arguments Entries {Σ O E} _ _ _ _.
Arguments acquire {Σ O E} _.
Arguments classify {Σ O E} _.
Arguments populate {Σ O E} _.
Arguments release {Σ O E} _.

Section Convert.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable p : list_conversion W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable impl : conversion_entries Σ O E.
  Local Notation get := (acquire impl).
  Local Notation test := (classify impl).
  Local Notation worker := (populate impl).
  Local Notation drop := (release impl).
  Local Notation refs := (success_refs hold).

  Definition services : iProp Σ :=
    rooted_operation runtime hold (first_iter p) get ∗
    exception_test_spec runtime (is_type_error p) test ∗
    rooted_operation runtime hold (list_from p) worker ∗
    drop_value_spec runtime hold (drop_ref p) drop.
  Definition implemented := realizable get /\ realizable test /\ realizable worker /\ realizable drop.

  Variable explain : O -> E -> W -> E -> W -> Prop.
  Variable carried : iProp Σ.
  Variable replace : binding Σ (O * E) E.
  Local Notation checked := (checked_binding get test replace).
  Local Notation diagnostic := (explanation_spec runtime hold (is_type_error p) explain carried replace).

  Definition transfer mode :=
    match mode with
    | BorrowInput => checked
    | ConsumeInput => cleanup_binding checked drop
    end.
  Definition entry mode := chain_binding (transfer mode) (cleanup_binding worker drop).
  Definition remaining mode x : iProp Σ :=
    match mode with BorrowInput => hold x | ConsumeInput => emp end.

  Lemma run_transfer mode x w :
    services -∗ diagnostic -∗ carried -∗ hold x -∗ runtime w None -∗
    run_effect runtime (transfer mode) x (handoff p explain mode x) w
      (λ out _, carried ∗ remaining mode x ∗ refs out).
  Proof.
    iIntros "(#Hget & #Htest & _ & #Hdrop) #Hreplace Hcarry Hx Hw".
    iPoseProof (run_checked runtime hold (first_iter p) (is_type_error p) explain
      carried get test replace x w with "Hget Htest Hreplace Hcarry Hx Hw") as "H".
    destruct mode; first done. iApply (run_cleanup with "H []").
    iIntros (out mid _) "(Hcarry & Hx & Hit) Hw".
    iApply (run_wand with "(Hdrop Hx Hw)"). iIntros (_) "H".
    iDestruct "H" as (after Hdrop) "Hw". iExists after. by iFrame.
  Qed.

  Lemma run_build it w :
    services -∗ hold it -∗ runtime w None -∗
    run_effect runtime (cleanup_binding worker drop) it (build p it) w (λ out _, refs out).
  Proof.
    iIntros "(_ & _ & #Hworker & #Hdrop) Hit Hw".
    iApply (run_cleanup with "(Hworker Hit Hw) []").
    iIntros (out mid _) "[Hit Hout] Hw".
    iApply (run_wand with "(Hdrop Hit Hw)"). iIntros (_) "H".
    iDestruct "H" as (after Hdrop) "Hw". iExists after. by iFrame.
  Qed.

  Lemma run_conversion mode x w :
    services -∗ diagnostic -∗ carried -∗ hold x -∗ runtime w None -∗
    run_effect runtime (entry mode) x (convert p explain mode x) w
      (λ out _, carried ∗ remaining mode x ∗ refs out).
  Proof.
    iIntros "#Hservices #Hreplace Hcarry Hx Hw".
    iPoseProof (run_transfer mode x w with "Hservices Hreplace Hcarry Hx Hw") as "H".
    iApply (run_chain with "H []").
    - by iIntros (e mid _) "$".
    - iIntros (it mid _) "(Hcarry & Hx & Hit) Hw".
      iApply (run_effect_frame with "Hcarry").
      iApply (run_effect_frame with "Hx"). by iApply (run_build with "Hservices Hit Hw").
  Qed.

  Lemma realize mode :
    implemented -> realizable replace -> realizable (entry mode).
  Proof.
    intros [Hget [Htest [Hworker Hdrop]]] Hreplace.
    have Hchecked := realize_checked get test replace Hget Htest Hreplace.
    unfold entry. apply realize_chain.
    - destruct mode; first done. exact (realize_cleanup _ _ Hchecked Hdrop).
    - exact (realize_cleanup _ _ Hworker Hdrop).
  Qed.
End Convert.
