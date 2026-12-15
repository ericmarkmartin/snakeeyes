From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectLoop ArrayDrain.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods OperatorPhase Loop
  BoundedLoop Realization RealizeEffects WithIterator.
From SnakeEyes.Runtime Require Import Length LengthHint WithIterator SequenceIterator
  Indexed Collections ArrayWorker Protocol IteratorDispatch.
From SnakeEyes.Iris Require Import Publication IteratorNext RootedOperation LengthConversion
  LengthHint SequenceIterator ArrayDrain.

(* Factor the StopIteration rule through the existing iterator binding.
   The callback can be chosen by a token saved at open time, or by an
   operation which performs fresh lookup on every invocation. *)
Section Reader.
  Context {Σ : gFunctors} {W O M N C A E : Type}.
  Variable m : array_worker W O M N C A E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable admitted : O -> M -> N -> W -> Prop.
  Variable has : M -> W -> O -> capability -> bool.
  Variable advance : M -> O -> effect W (option O) E.
  Variable stop : E -> bool.
  Variable dismiss : E -> W -> W -> Prop.
  Variable raw : M -> binding Σ O (api_result (option O) E).
  Variable test : binding Σ E bool.
  Variable clear : binding Σ E unit.

  Definition reader := dependent_binding (λ a : O * M,
    reindex_binding (next_binding (raw a.2) test clear) (λ arg : O * M, arg.1)).

  Lemma read_normalized :
    (∀ it token, read m it token = iterator_next (advance token) stop dismiss it) ->
    (∀ it token c w, active m it token admitted c w ->
      supports CheckIterator (has token w it) = true) ->
    (□ ∀ token, next_entry_spec runtime (logical_handle hold) hold
      (has token) (advance token) (raw token)) -∗
    stop_test_spec runtime stop test -∗ dismiss_stop_spec runtime stop dismiss clear -∗
    read_spec m runtime hold admitted reader.
  Proof.
    intros Hread Hvalid. iIntros "#Hraw #Hstop #Hclear !>" (it token c w Hactive) "Hit Hw".
    have Hhas := Hvalid it token c w Hactive. rewrite Hread.
    iPoseProof (implement_next runtime (logical_handle hold) hold (has token)
      (advance token) stop dismiss (raw token) test clear with "Hraw Hstop Hclear") as "#Hnext".
    iPoseProof ("Hnext" $! it it w with "[//] [Hit] Hw") as "H"; first by iFrame.
    iApply (run_effect_wand with "H"). by iIntros (r last _) "[[_ $] $]".
  Qed.
End Reader.

Section Link.
  Context {Σ : gFunctors} {W O M C D E : Type} {maximum : Z}.
  Local Notation len := (length_value maximum).
  Variable get : O -> effect W O E.
  Variable capture : W -> O -> M.
  Variable hint : hint_protocol W O E maximum.
  Variable defaults : array_kind -> len.
  Variable allocate : effect W O E.
  Variable lists : O -> array_worker W O M len C unit E.
  Variable tuples : array_worker W O unit len D O E.
  Local Notation m := (protocol get capture hint defaults allocate lists tuples).
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation result := (api_result O E).
  Variable open_it : binding Σ O result.
  Variable snapshot : binding Σ O M.
  Variable predict : array_kind -> binding Σ O (api_result len E).
  Variable reserve : binding Σ unit result.
  Variable push : O -> binding Σ (O * M * len) (api_result unit E).
  Variable seal : binding Σ (O * unit * len) result.
  Variable drop : binding Σ O unit.

  Definition list_worker :=
    (□ ∀ dst, builder_spec (lists dst) runtime hold (may_extend m dst)
      (hold dst) (λ _, emp%I) (push dst))%I.
  Definition tuple_worker :=
    builder_spec tuples runtime hold (may_build m) emp%I hold seal.

  Lemma list_worker_exact : list_worker ⊣⊢ push_spec m runtime hold push.
  Proof. done. Qed.
  Lemma tuple_worker_exact : tuple_worker ⊣⊢ tuple_spec m runtime hold seal.
  Proof.
    iSplit; iIntros "#H !>" (it [] n w Hvalid) "HP Hit Hw";
      by iApply ("H" $! it tt n w with "[//] HP Hit Hw").
  Qed.

  Lemma implementation :
    rooted_operation runtime hold get open_it -∗
    capture_spec runtime hold capture snapshot -∗
    (□ ∀ kind, hint_spec hint (defaults kind) runtime hold (predict kind)) -∗
    reserve_spec m runtime hold reserve -∗ list_worker -∗ tuple_worker -∗
    drop_value_spec runtime hold (release_hint hint) drop -∗
    □ ∀ kind, rooted_operation runtime hold (collect_iterator m kind)
      (SequenceIterator.entry open_it snapshot predict reserve push seal drop kind).
  Proof.
    rewrite list_worker_exact tuple_worker_exact.
    exact (SequenceIterator.implementation m runtime hold open_it snapshot
      predict reserve push seal drop).
  Qed.
End Link.
