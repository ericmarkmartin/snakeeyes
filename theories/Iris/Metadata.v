From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Metadata.
From SnakeEyes.Iris Require Import Contract.

Section Metadata.
  Context {Σ : gFunctors} {P Q : Type}.
  Variable b : build.
  Variable address : information -> P.
  Variable static : P -> text -> iProp Σ.
  Variable null : P.
  Variable configured : paths -> iProp Σ.
  Variable wide : P -> Q -> text -> iProp Σ.
  Local Notation operation := (binding Σ unit P).

  Definition info_spec key (entry : operation) : iProp Σ :=
    (□ run entry tt (λ p, ⌜p = address key⌝ ∗ static p (constant b key)))%I.

  (* Static read shares can coexist. Repeated calls expose the same
     address, even if the client retained the previous share. *)
  Lemma run_twice key entry :
    info_spec key entry -∗ run entry tt (λ p, static p (constant b key) ∗
      run entry tt (λ q, ⌜p = q⌝ ∗ static q (constant b key)))%I.
  Proof.
    iIntros "#Hapi". iApply (run_wand with "Hapi"). iIntros (p) "[-> $]".
    iApply (run_wand with "Hapi"). iIntros (q) "[-> $]". done.
  Qed.

  (* Path storage can change on reconfiguration. Return the exact share
     before releasing the configuration for another operation. *)
  Definition path_result settings key p : iProp Σ :=
    match field settings key with
    | None => (⌜p = null⌝ ∗ configured settings)%I
    | Some data => (⌜p ≠ null⌝ ∗ ∃ q,
        wide p q data ∗ (wide p q data -∗ configured settings))%I
    end.

  Definition path_spec key (entry : operation) : iProp Σ :=
    (□ ∀ settings, configured settings -∗ run entry tt (path_result settings key))%I.

  Lemma run_unset key entry :
    path_spec key entry -∗ configured empty_paths -∗
    run entry tt (λ p, ⌜p = null⌝ ∗ configured empty_paths)%I.
  Proof.
    iIntros "#Hapi Hstate". iApply (run_wand with "(Hapi Hstate)").
    iIntros (p). rewrite /path_result empty_field. auto.
  Qed.

  Lemma run_explicit entry settings data :
    explicit_path settings = Some data ->
    path_spec SearchPath entry -∗ configured settings -∗
    run entry tt (λ p, ⌜p ≠ null⌝ ∗ ∃ q,
      wide p q data ∗ (wide p q data -∗ configured settings))%I.
  Proof.
    iIntros (Hexplicit) "#Hapi Hstate". iApply (run_wand with "(Hapi Hstate)").
    iIntros (p). rewrite /path_result (path_override _ _ Hexplicit). auto.
  Qed.
End Metadata.
