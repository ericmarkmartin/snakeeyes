From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects VectorArguments VectorCall.
From SnakeEyes.Iris Require Import Contract Effects Argument ObjectCall Publication Loan
  VectorCall VectorDispatch VectorKeys.

Section Export.
  Context {Σ : gFunctors} `{Countable Id} {W Key Slot E Handle Frame V P : Type}.
  Variable m : vector_model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable receiver : Handle -> Id -> iProp Σ.
  Variable parameters : vector_entry -> Frame -> option Id -> vector_args Id -> iProp Σ.
  Variable kind : vector_entry.
  Local Notation frame := (option Id * vector_args Id)%type.
  Local Notation result := (api_result Id E).
  Local Notation entry := (binding Σ (Id * vector_args Id) result).

  (* Resolving a physical frame lends its values and the names tuple.
     The restoring wand also accounts for storage and any prefix rights.
     Nothing in this interface grants a write to the argument vector. *)
  Definition frame_loan_spec (unpack : binding Σ Frame frame) : iProp Σ :=
    (□ ∀ fr f names a w, ⌜ready m kind w f names a⌝ -∗
      parameters kind fr names a -∗ runtime w None -∗ run unpack fr (λ actual,
        ⌜actual = (names,a)⌝ ∗ supplied_refs hold names a ∗
        (supplied_refs hold names a -∗ parameters kind fr names a) ∗ runtime w None))%I.

  Variable resolve : binding Σ Handle Id.
  Variable unpack : binding Σ Frame frame.
  Variable denotes : V -> option P -> Prop.
  Variable owns : P -> Id -> iProp Σ.
  Variable publish : binding Σ result V.

  Definition vector_export (calls : option Id -> entry) : binding Σ (Handle * Frame) result :=
    owned_binding denotes owns (loan_binding (pair_binding resolve unpack)
      (publish_binding (dependent_binding (λ p,
        reindex_binding (calls p.2.1) (λ q, (q.1,q.2.2)))) publish)).

  Lemma export_vector calls :
    loan_spec runtime receiver hold resolve -∗ frame_loan_spec unpack -∗
    (□ ∀ names, supplied_vector_spec m runtime hold names kind (calls names)) -∗
    publication_spec runtime hold denotes owns publish -∗
    vector_spec m runtime receiver parameters kind (vector_export calls).
  Proof.
    iIntros "#Hresolve #Hunpack #Hcall #Hpublish !>" (p fr f names a w Hready) "Hp Hfr Hw".
    iApply (run_wand resolve with "(Hresolve Hp Hw)"). iIntros (x) "(-> & Hf & Hp & Hw)".
    iPoseProof ("Hunpack" $! fr f names a w with "[//] Hfr Hw") as "H".
    iApply (run_wand unpack with "H"). iIntros (actual) "(-> & Ha & Hfr & Hw)".
    iApply (publish_run runtime hold denotes owns (calls names) publish (f,a) (perform m kind f a)
      w (λ _ _, receiver p f ∗ parameters kind fr names a)%I with "Hpublish").
    iPoseProof ("Hcall" $! names f a w with "[//] Hf Ha Hw") as "H".
    iApply (run_effect_wand with "H"). iIntros (out after _) "(Hf & Ha & $)".
    iSplitL "Hp Hf"; [by iApply "Hp"|by iApply "Hfr"].
  Qed.

  Lemma export_flat acquire release calls :
    loan_spec runtime receiver hold resolve -∗ frame_loan_spec unpack -∗
    acquire_names_spec m runtime hold acquire -∗ release_names_spec runtime hold release -∗
    (□ ∀ names, flat_vector_spec m runtime hold names kind (calls names)) -∗
    publication_spec runtime hold denotes owns publish -∗
    vector_spec m runtime receiver parameters kind
      (vector_export (λ names, with_keys acquire release (calls names))).
  Proof.
    iIntros "#Hresolve #Hunpack #Hacquire #Hrelease #Hcall #Hpublish".
    iApply (export_vector with "Hresolve Hunpack [] Hpublish").
    iIntros "!>" (names). by iApply (implement_keys with "Hacquire Hrelease (Hcall)").
  Qed.
End Export.
