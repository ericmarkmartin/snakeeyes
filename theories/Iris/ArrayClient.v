From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectProgram Indexed Collections
  Length LengthHint SequenceIterator ArrayDrain ArrayProgram ArrayResize
  HintExample ArrayDrainExample ArrayClient.
From SnakeEyes.Iris Require Import Contract Effects Methods RootedOperation LengthConversion
  Ownership Realization RealizeEffects GraphTransition RootExchange WithIterator
  LengthHint SequenceIterator ArrayDrain ArrayProgram ArrayBound HintExample ArrayDrainExample.

Section Service.
  Context `{!objectsG Σ obj, !ghost_varG Σ (ArrayDrainExample.world * option obj)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable f : failure.
  Variable n : length_value maximum.
  Local Notation runtime := (account γ pool η kept).
  Local Notation hold := (root γ).
  Local Notation result := (api_result obj obj).
  Local Notation m := (ArrayClient.protocol f n).

  Definition produce {A : Type} x : binding Σ A result :=
    RootExchange.call γ pool η kept (λ _ : A, ret x) (λ _, []) (λ y, [y]).

  Lemma produce_ok {A : Type} x (a : A) w :
    runtime w None -∗ run_effect runtime (produce x) a (succeed x) w
      (λ out _, success_refs hold out).
  Proof.
    iIntros "Hw". iExists w,None. iFrame. iSplit; first by rewrite RootExchange.none.
    iIntros "Hw Hx". iExists w. iFrame. iSplit; first done.
    by rewrite /success_refs RootExchange.one.
  Qed.

  Lemma realize_produce {A} x : realizable (@produce A x).
  Proof. apply RootExchange.realize_call. exact pool_live. Qed.

  Local Notation reserve := (@produce unit Target).
  Local Notation open_it := (@produce obj Iterator).
  Local Notation empty := (no_capture (Σ:=Σ) (O:=obj)).

  Definition drop := exchange γ pool η kept
    (λ x w err, (tt,close x err w,err)) (λ x, [x]) (λ _, []).

  Definition predict (_ : array_kind) := pure_binding (Σ:=Σ) (E:=obj) (λ _ : obj, n).
  Definition budget (_ : obj * unit * length_value maximum) (w : ArrayDrainExample.world) :=
    S (length (input w)).
  Definition push dst := ArrayBound.entry γ pool η kept (list_program f dst)
    (private ListPayload) (λ _, []) (Raised Overflow) budget.
  Definition seal := ArrayBound.entry γ pool η kept (tuple_program f)
    (private TuplePayload) (λ x, [x]) (Raised Overflow) budget.
  Definition entry := SequenceIterator.entry open_it empty predict reserve push seal drop.

  Lemma realize kind : realizable (entry kind).
  Proof.
    refine (SequenceIterator.realize_entry open_it empty predict reserve push seal drop
      _ _ _ _ _ _ _ kind).
    - apply realize_produce.
    - iIntros (it Φ) "H". by iExists tt.
    - intros k. apply realize_pure.
    - apply realize_produce.
    - intros dst. exact (ArrayBound.realize_entry γ pool η kept (list_program f dst)
        (private ListPayload) (λ _, []) (Raised Overflow) budget pool_live).
    - exact (ArrayBound.realize_entry γ pool η kept (tuple_program f)
        (private TuplePayload) (λ x, [x]) (Raised Overflow) budget pool_live).
    - apply realize_exchange. exact pool_live.
  Qed.

  Lemma release_ok :
    ⊢ drop_value_spec runtime hold (release_hint (hints m)) drop.
  Proof.
    iIntros "!>" (x err w) "Hx Hw". iExists w,err. iFrame "Hw".
    iSplitL "Hx"; first by rewrite RootExchange.one.
    iIntros "Hw _". iExists (close x err w). by iFrame.
  Qed.

  Lemma estimate_ok kind :
    ⊢ hint_spec (hint n) (defaults kind) runtime hold (predict kind).
  Proof.
    iIntros "!>" (x w) "Hx Hw". iExists w. iFrame.
    iPureIntro. by apply (estimate_at n kind x w).
  Qed.

  Lemma push_ok : ⊢ push_spec m runtime hold push.
  Proof.
    iIntros "!>" (dst).
    iPoseProof (ArrayBound.implementation γ pool η kept (list_program f dst)
      (private ListPayload) (λ _, []) (Raised Overflow) budget admitted rank
      (may_extend m dst) (hold dst)
      (decreasing ListPayload f dst (λ _, dst) (λ _, tt))
      (bounded ListPayload f dst (λ _, dst) (λ _, tt))
      (λ it token n w _, Nat.lt_succ_diag_r (length (input w)))) as "#H".
    iIntros "!>" (it token size w Hready) "Hdst Hit Hw".
    iApply (run_effect_wand with "(H [//] Hdst Hit Hw)").
    iIntros (r after _) "[$ [$ _]]". by destruct r.
  Qed.

  Lemma seal_ok : ⊢ tuple_spec m runtime hold seal.
  Proof.
    iPoseProof (ArrayBound.implementation γ pool η kept (tuple_program f)
      (private TuplePayload) (λ x, [x]) (Raised Overflow) budget admitted rank
      (may_build m) emp%I
      (decreasing TuplePayload f Target target target)
      (bounded TuplePayload f Target target target)
      (λ it token n w _, Nat.lt_succ_diag_r (length (input w)))) as "#H".
    iIntros "!>" (it [] size w Hready) "_ Hit Hw".
    iPoseProof ("H" $! it tt size w with "[//] [] Hit Hw") as "Hrun"; first done.
    iApply (run_effect_wand with "Hrun"). iIntros ([x|e] after _) "(_ & Hit & Hx)".
    - rewrite /success_refs RootExchange.one. by iFrame.
    - by iFrame.
  Qed.

  Lemma implementation :
    ⊢ □ ∀ kind, rooted_operation runtime hold (collect_iterator m kind) (entry kind).
  Proof.
    iApply (SequenceIterator.implementation m runtime hold open_it empty predict
      reserve push seal drop with "[] [] [] [] [] [] []").
    - iIntros "!>" (x w) "Hx Hw". iApply (run_effect_frame with "Hx").
      iApply (produce_ok Iterator x w with "Hw").
    - iIntros "!>" (it w) "Hit Hw". by iFrame.
    - iIntros "!>" (kind). iApply estimate_ok.
    - iIntros "!>" (w) "Hw". iApply (produce_ok Target tt w with "Hw").
    - iApply push_ok.
    - iApply seal_ok.
    - iApply release_ok.
  Qed.
End Service.
