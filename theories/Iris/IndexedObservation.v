From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing CheckGraph Result Effects EffectTrace
  Integral MethodIndex Conversion IndexedInteger IndexedResult IndexedPool IndexedObservation.
From SnakeEyes.Iris Require Import Contract Effects Ownership Tracing GraphBootstrap GraphTransition
  Realization StorageRead Methods Publication LengthConversion MethodIndex RealizeMethodIndex
  IndexedResult IndexedAcquisition ObjectCall RootedOperation Loan RealizeEffects.

Local Notation result := (api_result nat nat).
Definition ready (out : result) :=
  available pool (pending out) /\ available pool (issue out).

Lemma live_spelling b : valid_base b -> ready (Returned (spelling_id b)).
Proof.
  intros [-> | [-> | [-> | ->]]]; split; first done.
  all: try done; apply check_live_exact; vm_compute; done.
Qed.

Lemma render_ready cfg w b : valid_base b -> ready (rendered cfg w b).
Proof.
  intros Hb. unfold rendered. destruct (delegated b (number cfg)); last by apply live_spelling.
  destruct (selected cfg w); first by apply live_spelling.
  all: split; try done; apply check_live_exact; vm_compute; done.
Qed.

Lemma copy_ready cfg : ready (copy_result cfg).
Proof.
  unfold copy_result. destruct (cannot_copy cfg); split; try done; apply check_live_exact; vm_compute; done.
Qed.

Section Implementation.
  Context `{!objectsG Σ nat, !ghost_varG Σ (history * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable cfg : plan.
  Local Notation hold := (root γ).
  Local Notation current := (state (W:=history) γ pool η).
  Local Notation proto := (protocol cfg).
  Local Notation m := (profile cfg).
  Local Notation step := (transition (W:=history) γ pool η).
  Local Notation ignore := (λ _, @None nat).

  Local Notation f := (service cfg).
  Local Notation loan := (logical_handle hold).
  Local Notation observe := (acquire γ η cfg).
  Local Notation release := (drop γ η).

  Definition probe := storage_read current (λ _ x, Some (Nat.eqb x integer)).
  Definition copy : binding Σ (nat * Z) result :=
    step (λ _ w _, (copy_result cfg,w ++ [Copy],pending (copy_result cfg))) ignore issue.
  Definition write : binding Σ (nat * Z * Z) result :=
    step (λ a w _, let out := rendered cfg w a.2 in
      (out,w ++ [Render a.1.1 a.2],pending out)) ignore issue.
  Definition reject : binding Σ Z result :=
    step (λ b w _, (Raised radix_id,w ++ [Invalid b],Some radix_id)) ignore issue.
  Definition normalize := index_entry observe probe copy release.
  Definition display := base_entry observe write reject release.

  Lemma probe_contract : ⊢ probe_spec m current hold probe.
  Proof.
    iIntros "!>" (x w) "Hx Hw". iApply (run_storage_read with "Hw"); first done.
    iIntros "Hw". iFrame. iPureIntro. exact (Nat.eqb_eq x integer).
  Qed.

  Lemma copy_contract : ⊢ copy_spec m current hold copy.
  Proof.
    iIntros "!>" ([tmp n] w Hn _) "Htmp Hw".
    destruct (number_of cfg tmp n Hn) as [_ ->].
    destruct (copy_ready cfg) as [He Ho].
    iApply (run_transition with "Hw []"); [exact He|exact Ho|done|].
    iIntros "Hw Hobj". iExists (w ++ [Copy]). iFrame "Hw Htmp".
    iSplit; first by iPureIntro; apply copy_exact.
    by destruct (copy_result cfg).
  Qed.

  Lemma render_contract : ⊢ render_spec m f current hold write.
  Proof.
    iIntros "!>" (b). iIntros "!>" ([tmp n] w Hn Hb) "Htmp Hw".
    destruct (number_of cfg tmp n Hn) as [_ ->].
    destruct (render_ready cfg w b Hb) as [He Ho].
    iApply (run_transition with "Hw []"); [exact He|exact Ho|done|].
    iIntros "Hw Hobj". iExists (w ++ [Render tmp b]). iFrame "Hw Htmp".
    iSplit; first by iPureIntro; apply (render_exact cfg tmp w b Hb).
    cbn [fst snd]. by destruct (rendered cfg w b).
  Qed.

  Lemma reject_contract : ⊢ invalid_spec f current hold reject.
  Proof.
    iIntros "!>" (b w Hb) "Hw".
    iApply (run_transition with "Hw []"); [apply check_live_exact; vm_compute; done|done|done|].
    iIntros "Hw _". iExists (w ++ [Invalid b]). iFrame. iPureIntro. by exists radix_id.
  Qed.

  Theorem index_contract : ⊢ rooted_operation current hold (public_index m) normalize.
  Proof.
    iApply implement_index; first apply methods_payload.
    - iApply acquire_contract.
    - iApply probe_contract.
    - iApply copy_contract.
    - iApply drop_spec.
  Qed.

  Theorem base_contract : ⊢ loan_operation current (hold_index hold) hold (base_action m f) display.
  Proof.
    iApply implement_base; first apply methods_payload.
    - iApply acquire_contract.
    - iApply render_contract.
    - iApply reject_contract.
    - iApply drop_spec.
  Qed.

  Definition index_call := publish_binding normalize publish_logical.
  Definition base_call := publish_binding display publish_logical.
  Local Notation owned := (owned_binding (E:=nat) (@eq (option nat)) loan).

  Lemma published_index :
    ⊢ index_spec m current loan (owned index_call).
  Proof.
    iApply (publish_rooted current hold (@eq (option nat)) loan publish_logical
      (public_index m) normalize).
    - iApply logical_publication.
    - iApply index_contract.
  Qed.

  Lemma published_base :
    ⊢ base_spec m f current loan (@eq Z) (owned base_call).
  Proof.
    iApply (publish_base m f current loan (@eq Z) hold (@eq (option nat)) loan
      publish_logical identity_binding display).
    - iIntros "!>" ([h i] [x b] w) "[[%Hh Hx] %Hi] Hw".
      cbn [fst snd] in Hh, Hi. subst h i.
      iFrame. iSplit; first done. iIntros "Hx". by iFrame.
    - iApply logical_publication.
    - iApply base_contract.
  Qed.

  Lemma realize_index_call : realizable index_call.
  Proof.
    apply realize_publication; last by iIntros (out Φ) "H"; iExists _.
    apply realize_index.
    - apply IndexedAcquisition.realize.
    - apply realize_storage_read.
    - apply realize_transition.
    - apply realize_transition.
  Qed.

  Lemma realize_base_call : realizable base_call.
  Proof.
    apply realize_publication; last by iIntros (out Φ) "H"; iExists _.
    apply realize_base; first apply IndexedAcquisition.realize.
    all: apply realize_transition.
  Qed.
End Implementation.
