From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory SequenceStorage Errors.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import CString.
From SnakeEyes.CPython Require Import Thread ReservePool ListRuntime DiagnosticCall
  DiagnosticLiteral DiagnosticInternal.

Section Resources.
  Context `{!refinedcG Σ}.
  Implicit Types (reserve : reserve_world -> option loc -> iProp Σ).

  (* Global constants can accompany the reserve through any sequence
     update. The thread state still has a single owner. *)
  Definition with_globals (G : iProp Σ) reserve pool err := (G ∗ reserve pool err)%I.

  Lemma globals_thread_access G reserve tls t :
    thread_access reserve tls t -∗ thread_access (with_globals G reserve) tls t.
  Proof.
    iIntros "#Htls !>" (pool err) "[HG Hr]".
    iDestruct ("Htls" with "Hr") as "[Ht Hback]". iFrame "Ht".
    iIntros "Ht". iFrame "HG". by iApply "Hback".
  Qed.

  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Local Notation rows := (list_runtime token γ η ptr outside resident).

  Section Base.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (rows reserve).

  Lemma list_runtime_globals G w err :
    rows (with_globals G reserve) w err ⊣⊢ G ∗ runtime w err.
  Proof.
    iSplit.
    - iIntros "Hw".
      iDestruct "Hw" as (roots pool Hlive) "(Hs & Hc & Hu & Hrows & HG & Hr)".
      iFrame "HG". iExists roots, pool. by iFrame.
    - iIntros "[HG Hw]".
      iDestruct "Hw" as (roots pool Hlive) "(Hs & Hc & Hu & Hrows & Hr)".
      iExists roots, pool. rewrite /with_globals. by iFrame.
  Qed.

  Lemma list_thread_access tls t :
    thread_access reserve tls t -∗ thread_access runtime tls t.
  Proof.
    iIntros "#Htls !>" (w err) "Hw".
    iDestruct "Hw" as (roots pool Hlive) "(Hs & Hc & Hu & Hrows & Hr)".
    iDestruct ("Htls" with "Hr") as "[Ht Hback]". iFrame "Ht".
    iIntros "Ht". iExists roots, pool. iFrame. iSplit; first done. by iApply "Hback".
  Qed.

  End Base.

  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (rows reserve).

  Lemma list_diagnostic_access d :
    thread_access reserve (diag_tls d) (diag_thread d) -∗
    diagnostic_access (rows (with_globals (error_symbol (diag_cell d) (diag_system d)) reserve)) d.
  Proof.
    iIntros "#Htls". iSplit.
    - iApply list_thread_access. by iApply globals_thread_access.
    - iIntros "!>" (w) "Hw". rewrite !list_runtime_globals.
      iDestruct "Hw" as "[$ Hw]". iIntros "Hs". by iFrame.
  Qed.

  Definition literal_globals (receiver : loc -> Id -> iProp Σ) cls cell h msg bytes :=
    (error_symbol cell h ∗ receiver h cls ∗ cstring msg bytes)%I.

  Variable model : error_model (sequence_world Id) Id loc.

  Lemma list_literal_access (receiver : loc -> Id -> iProp Σ) cls cell h msg bytes :
    (□ ∀ w, receiver h cls -∗ runtime w None -∗
      ⌜class_valid (exceptions model) w cls⌝) -∗
    literal_access model (rows (with_globals (literal_globals receiver cls cell h msg bytes) reserve))
      runtime receiver cls cell h msg bytes.
  Proof.
    iIntros "#Hvalid !>" (w) "Hw".
    iEval (rewrite list_runtime_globals) in "Hw".
    iDestruct "Hw" as "[(Hsym & Hcls & Hmsg) Hw]".
    iDestruct ("Hvalid" with "Hcls Hw") as %Hcls.
    iFrame. iSplit; first done. iIntros (after err) "Hsym Hcls Hmsg Hw".
    rewrite list_runtime_globals /literal_globals. by iFrame.
  Qed.

  Local Notation handle := (list_handle γ ptr resident).

  Lemma list_literal_live cls cell h msg bytes :
    (∀ w, live (sequence_heap w) cls -> class_valid (exceptions model) w cls) ->
    ⊢ literal_access model (rows (with_globals (literal_globals handle cls cell h msg bytes) reserve))
      runtime handle cls cell h msg bytes.
  Proof.
    intros Hvalid. iApply list_literal_access. iIntros "!>" (w) "Hcls Hw".
    iDestruct "Hw" as (roots pool Hlive) "(Hs & _)".
    iDestruct (list_handle_live γ η ptr resident w roots h cls Hlive with "Hs Hcls") as %[_ Hcls].
    by iPureIntro; apply Hvalid.
  Qed.
End Resources.
