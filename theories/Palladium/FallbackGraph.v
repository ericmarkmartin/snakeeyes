From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase Ownership RootList Size Interop.
From SnakeEyes.Palladium Require Import Language Binding StackWP ParticipantSum
  RetryBinding FallbackControl FallbackWP.

Definition selected_refs {Id} (pair : Id * option Id) :=
  pair.1 :: match pair.2 with Some g => [g] | None => [] end.

Definition fallback_live {W L} `{Countable Id} (heap : W -> object_heap Id)
    (choose : W -> L -> list Id -> Id * option Id) key :=
  ∀ w raw, heap_closed (heap w) -> Forall (live (heap w)) raw ->
    Forall (live (heap w)) (selected_refs (choose w key raw)).

Section Graph.
  Context {W L : Type} `{Countable Id, !objectsG Σ Id}.
  Variable choose : W -> L -> list Id -> Id * option Id.
  Variable key : L.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Hypothesis Hlive : fallback_live heap choose key.
  Local Notation runtime := (graph_runtime heap γ id extra).
  Local Notation hold := (root γ).
  Local Notation refs := (positional_refs hold).

  Lemma refs_pair pair :
    list_roots γ (selected_refs pair) ⊣⊢ hold pair.1 ∗ accepted_ref hold pair.2.
  Proof.
    destruct pair as [p [f|]]; rewrite /selected_refs /accepted_ref /list_roots;
      cbn [fst snd]; by rewrite !big_sepL_cons big_sepL_nil ?right_id.
  Qed.

  Lemma reserve_fallback w raw :
    let pair := choose w key raw in
    refs raw -∗ runtime w None ==∗
      hold pair.1 ∗ accepted_ref hold pair.2 ∗ refs raw ∗ runtime w None ∗
      (∀ t err, hold pair.1 -∗ accepted_ref hold pair.2 -∗ runtime t err ==∗ runtime t err).
  Proof.
    intros pair. iIntros "Hraw [Hg He]". iDestruct "Hg" as (rs) "[Hs _]".
    iDestruct (store_closed with "Hs") as %Hclosed.
    iDestruct (list_roots_live with "Hs Hraw") as %Hargs.
    iMod (acquire_list_roots _ _ _ _ (Hlive _ _ Hclosed Hargs) with "Hs") as "[Hs Hnew]".
    iEval (rewrite refs_pair) in "Hnew". iDestruct "Hnew" as "[Hf Hg]".
    iModIntro. iFrame "Hf Hg Hraw". iSplitL "Hs He"; first by iFrame "He"; iExists _; iFrame.
    iIntros (t err) "Hf Hg [Hstore He]". iDestruct "Hstore" as (roots) "[Hs Herr]".
    iMod (release_list_roots γ _ _ (selected_refs pair) with "Hs [Hf Hg]") as "Hs".
    { rewrite refs_pair. by iFrame. }
    iModIntro. iFrame "He". iExists _. by iFrame.
  Qed.

  Context {Frame Native C K : Type}
    `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable matches : Id -> bool.
  Variable release : Id -> W -> W -> Prop.
  Variable p : procedures W Id Id Frame Native C K.
  Variable member : participant_embedding (fallback_service choose matches release) (program_part p).
  Variable δ : gname.
  Local Notation m := (stack_semantics p).
  Local Notation shared := (physical δ runtime).
  Local Notation entry := (member_label member key).

  Theorem graph_fallback_body :
    supports_release release runtime -∗ call_spec m shared hold (stack_call p δ) -∗
    body_spec m shared hold entry (stack_body p δ entry).
  Proof.
    apply (fallback_body choose matches release p member runtime hold δ key reserve_fallback).
  Qed.
End Graph.
