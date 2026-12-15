From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ConsumeIterator IterableSet
  IterableScenario IterableChecks.
From SnakeEyes.Iris Require Import Contract Effects Keyed Methods OperatorPhase
  Publication RootedOperation Ownership IteratorNext ExceptionFilter LengthConversion
  GraphTransition IterablePool IterableSet Realization.

(* This proof also applies to KeyError and AttributeError filters. *)
Lemma realize_filter {Σ O E H}
    (entry : binding Σ H (api_result (option O) E))
    (test : binding Σ E bool) (dismiss : binding Σ E unit) :
  realizable entry -> realizable test -> realizable dismiss ->
  realizable (filter_binding entry test dismiss).
Proof.
  iIntros (Hentry Htest Hclear x Φ) "H".
  iMod (Hentry x _ with "H") as ([key|e]) "H".
  - by iExists (Returned key).
  - iMod (Htest e _ with "H") as ([|]) "H".
    + iMod (Hclear e _ with "H") as (_) "H". by iExists (Returned None).
    + by iExists (Raised e).
Qed.

Definition test_stop {Σ} : binding Σ obj bool.
Proof.
  refine {| run := λ e Φ, Φ (stop e) |}.
  iIntros (e Φ Ψ) "H Hk". by iApply "Hk".
Defined.

Section Events.
  Context `{!objectsG Σ obj, !ghost_varG Σ (world * option obj)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable p : phase.
  Local Notation runtime := (state (W := world) γ pool η).
  Local Notation hold := (root γ).
  Local Notation loan := (logical_handle hold).
  Local Notation m := (constructor p).
  Local Notation stream := (protocol p).

  Definition alloc := call γ η (reserve p) Some.
  Definition get := call γ η (open_source p) Some.
  Definition advance := call γ η (raw p) id.
  Definition put := call γ η (λ a : obj * obj, insert a.2) (λ _, None).
  Definition dismiss : binding Σ obj unit :=
    transition γ pool η (λ _ w _, (tt, ClearStop :: w, None)) (λ _, None) (λ _, None).
  Definition drop : binding Σ obj unit :=
    transition γ pool η (λ x w err, (tt, Release x err :: w, err)) Some (λ _, None).
  Definition seal : binding Σ (bool * obj) unit :=
    transition γ pool η (λ a w err, (tt, Track a.1 :: w, err)) (λ _, None) (λ _, None).
  Definition next := next_binding advance test_stop dismiss.

  Lemma alloc_ok : ⊢ allocation_spec m runtime hold alloc.
  Proof.
    iIntros "!>" (frozen w) "Hw".
    iApply (call_spec γ η (reserve p) Some frozen w with "Hw"). iIntros "Hw Hx".
    iExists (reserve p frozen w).2. iFrame "Hw". iSplit; first done.
    destruct (reserve p frozen w) as [[x|e] mid]; done.
  Qed.

  Lemma get_ok : ⊢ rooted_operation runtime hold (open_stream stream) get.
  Proof.
    iIntros "!>" (src w) "Hsrc Hw".
    iApply (call_spec γ η (open_source p) Some src w with "Hw"). iIntros "Hw Hx".
    iExists (open_source p src w).2. iFrame "Hw Hsrc". iSplit.
    - iPureIntro. by apply opens_at.
    - destruct (open_source p src w) as [[x|e] mid]; done.
  Qed.

  Lemma advance_ok : ⊢ next_entry_spec runtime loan hold has (script (raw p)) advance.
  Proof.
    iIntros "!>" (h it w _) "Hit Hw". iDestruct "Hit" as "[-> Hit]".
    iApply (call_spec γ η (raw p) id it w with "Hw"). iIntros "Hw Hx".
    iExists (raw p it w).2. iFrame "Hw Hit". iSplit; first done.
    destruct (raw p it w) as [[val|e] mid]; by iFrame.
  Qed.

  Lemma next_ok : ⊢ next_entry_spec runtime loan hold has (next_item stream) next.
  Proof.
    iApply (implement_next runtime loan hold has (script (raw p)) stop clear
      advance test_stop dismiss with "[] [] []").
    - iApply advance_ok.
    - iIntros "!>" (e w) "Hw". by iFrame.
    - iIntros "!>" (e w _) "Hw".
      iExists w,(Some e). iFrame. repeat (iSplit; first done).
      iIntros "Hw _". iExists (ClearStop :: w). by iFrame.
  Qed.

  Lemma put_ok :
    ⊢ keyed_spec runtime loan loan unrestricted (accept_item stream) put.
  Proof.
    iIntros "!>" (a b x key w _) "[-> Hx] [-> Hkey] Hw".
    iApply (call_spec γ η (λ a : obj * obj, insert a.2) (λ _, None)
      (x,key) w with "Hw"). iIntros "Hw _".
    iExists (insert key w).2. by iFrame.
  Qed.

  Lemma drop_ok : ⊢ drop_value_spec runtime hold (release_item stream) drop.
  Proof.
    iIntros "!>" (x err w) "Hx Hw". iExists w,err. iFrame "Hx Hw".
    iSplit; first by iPureIntro; apply pool_available. repeat (iSplit; first done).
    iIntros "Hw _". iExists (Release x err :: w). by iFrame.
  Qed.

  Lemma seal_ok : ⊢ tracking_spec m base runtime hold seal.
  Proof.
    iIntros "!>" (frozen x w Hready) "Hx Hw".
    destruct Hready as (src & before & mid & _ & [Halloc _] & _).
    have Htarget : x = Target by destruct p; inversion Halloc.
    subst x. iExists w,None. iFrame "Hw". repeat (iSplit; first done).
    iIntros "Hw _". iExists (Track frozen :: w). iFrame. iPureIntro. by apply sealed_at.
  Qed.

  Lemma realize_next : realizable next.
  Proof.
    apply realize_filter.
    - apply realize_call.
    - iIntros (e Φ) "H". by iExists (stop e).
    - apply realize_transition.
  Qed.
End Events.
