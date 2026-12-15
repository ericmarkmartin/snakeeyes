From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Truth Text IndexedInteger
  ParseUnits ParseSimple ParseScalars.
From SnakeEyes.Iris Require Import Contract Effects ParseUnits ParseSimple ParseStore.

Section Scalars.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable m : scalar_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Local Notation nums := (integers m).
  Local Notation scalar_entry := (binding Σ H (api_result Z E)).

  Variable test : binding Σ H (api_result bool E).
  Definition predicate_entry : scalar_entry :=
    chain_binding test (pure_binding (truth_int IsTrue)).

  Lemma implement_predicate :
    unary_spec runtime receiver (truth m) test -∗
    unary_spec runtime receiver (convert m Predicate) predicate_entry.
  Proof.
    iIntros "#Htest !>" (h x w) "Hx Hw".
    iApply (run_unary with "Htest Hx Hw"). iIntros ([b|e] after Hstep) "Hx Hw";
      iExists after; iFrame; iPureIntro; apply truth_exact.
    - by exists (Returned b).
    - by exists (Raised e).
  Qed.

  (* A successful index call returns a temporary strong handle and
     evidence of its numeric value. Overflow still consumes that handle,
     with the new exception installed. *)
  Variable temporary : O -> Z -> iProp Σ.
  Variable acquire : binding Σ H (api_result (O * Z) E).
  Variable read : binding Σ (O * Z) (api_result Z E).
  Variable drop : binding Σ (O * Z) unit.

  Definition index_spec :=
    (□ ∀ h x w, receiver h x -∗ runtime w None -∗
      run_effect runtime acquire h (index nums x) w (λ r _,
        receiver h x ∗ match r with
        | Returned (obj,n) => temporary obj n
        | Raised _ => emp
        end))%I.

  Definition read_spec :=
    (□ ∀ obj n w, temporary obj n -∗ runtime w None -∗
      run_effect runtime read (obj,n) (read_size nums n) w (λ _ _, temporary obj n))%I.

  Definition drop_spec :=
    (□ ∀ obj n w err, temporary obj n -∗ runtime w err -∗
      run drop (obj,n) (λ _, ∃ after, ⌜release nums obj err w after⌝ ∗
        runtime after err))%I.

  Definition size_entry : scalar_entry := chain_binding acquire (cleanup_binding read drop).

  Lemma implement_size :
    index_spec -∗ read_spec -∗ drop_spec -∗
    unary_spec runtime receiver (convert m SignedSize) size_entry.
  Proof.
    iIntros "#Hindex #Hread #Hdrop !>" (h x w) "Hx Hw".
    iApply (run_chain runtime acquire (cleanup_binding read drop) h (index nums x)
      (λ p, cleanup (release nums) p.1 (read_size nums p.2)) w _
      (λ _ _, receiver h x) with "(Hindex Hx Hw) []").
    - iIntros (e after _) "[$ _]".
    - iIntros ([obj n] mid _) "[Hx Hobj] Hw".
      iApply (run_cleanup runtime read drop (obj,n) (read_size nums n)
        (λ r, release nums r.1) mid (λ _ _, temporary obj n) (λ _ _, receiver h x) with "(Hread Hobj Hw)").
      iIntros (r ready _) "Hobj Hw".
      iApply (run_wand with "(Hdrop Hobj Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hdrop) "Hw". iExists after. by iFrame.
  Qed.

  Variable other : scalar -> scalar_entry.
  Definition dispatch a : scalar_entry :=
    match a with
    | Predicate => predicate_entry
    | SignedSize => size_entry
    | _ => other a
    end.

  Context {D F : Type}.
  Variable kind : D -> scalar.
  Variable original : D -> iProp Σ.
  Variable initialized : D -> Z -> iProp Σ.
  Variable write : binding Σ (D * Z) unit.
  Variable name : F -> text -> iProp Σ.
  Variable supported : scalar -> Prop.
  Local Notation step := (convert m).
  Local Notation slot := (destination kind original initialized).

  (* Support can be restricted to p and n. No implementation of a
     different unit is needed when every destination carries one
     of those two tags. *)
  Theorem implement_scalars count start :
    (forall d, original d -∗ ⌜supported (kind d)⌝ ∗ original d) ->
    start_spec (scalars m) runtime receiver name count start -∗
    unary_spec runtime receiver (truth m) test -∗ index_spec -∗ read_spec -∗ drop_spec -∗
    compute_spec other step runtime receiver
      (λ a, supported a /\ a ≠ Predicate /\ a ≠ SignedSize) -∗
    store_spec kind original initialized write step -∗
    tuple_spec (scalars m) runtime receiver slot name count
      (tuple_binding (keep_binding (compute_store kind dispatch write)) no_cleanup start).
  Proof.
    iIntros (Hkind) "Hstart #Ht #Ha #Hr #Hd #Hother Hwrite".
    iApply (implement_stores kind original initialized dispatch write step runtime receiver
      supported (arguments m) spelling name count start Hkind with "Hstart [] Hwrite").
    iIntros "!>" (a Hsupported).
    have Hcases : a = SignedSize \/ a = Predicate \/ (a ≠ Predicate /\ a ≠ SignedSize)
      by destruct a; intuition congruence.
    destruct Hcases as [-> | [-> | Hother]].
    - iApply (implement_size with "Ha Hr Hd").
    - iApply (implement_predicate with "Ht").
    - have Hdispatch : dispatch a = other a by destruct a; naive_solver.
      rewrite Hdispatch. iApply "Hother". done.
  Qed.
End Scalars.
