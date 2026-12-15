From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls Methods VectorArguments VectorCall
  CallDispatch VectorDispatch.
From SnakeEyes.Iris Require Import Contract Effects Argument Ownership Methods ItemCalls
  CallDispatch VectorArguments VectorCall MethodLookup VectorForward.

Section Application.
  Context {Σ : gFunctors} `{Countable Id} {W Slot Key E : Type}.
  Variable base : vector_model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable names : option Id.
  Local Notation frame := (vector_refs hold names).
  Local Notation guarded := (guarded_call_spec runtime hold frame).

  Definition flat_vector_spec kind :=
    guarded (λ w f, ready base kind w f names) (perform base kind).

  Lemma implement_named_entry lookup call drop :
    item_call_spec runtime hold hold (found_ref hold) (lookup_method base) lookup -∗
    flat_vector_spec FunctionEntry call -∗
    target_drop_spec (methods base) runtime (λ t, hold (method_function t)) drop -∗
    reentry_spec base runtime hold names -∗
    flat_vector_spec MethodEntry (named_binding lookup call drop).
  Proof. exact (implement_forward base runtime hold names lookup call drop). Qed.

  Variable plan : application_plan W Id (vector_args Id) E.
  Local Notation choice := (call_choice (calls base) plan).
  Local Notation step := (call_step plan (direct base)).
  Local Notation valid := (λ w f, ready base FunctionEntry w f names).
  Local Notation branch := (branch_valid (calls base) plan valid).

  Lemma implement_vector_dispatch read steps :
    item_choice_spec runtime hold frame choice read -∗
    (□ ∀ k, guarded (branch k) (step k) (steps k)) -∗
    guarded valid (direct (install_vector_calls base plan)) (item_selection read steps).
  Proof.
    iIntros "#Hread #Hsteps".
    iPoseProof (implement_dispatch (calls base) plan runtime hold frame valid
      (direct base) read steps with "Hread Hsteps") as "#Hcall".
    iIntros "!>" (f a w Hv) "Hf Ha Hw".
    iApply (run_wand (item_selection read steps) with "(Hcall [//] Hf Ha Hw)").
    iIntros (out) "H". iDestruct "H" as (after Haction) "[Hrefs Hw]".
    iExists after. iFrame. iPureIntro. by apply vector_installed_exact.
  Qed.

  Lemma keep_vector_call call :
    flat_vector_spec FunctionEntry call -∗ guarded (branch ExistingCall) (step ExistingCall) call.
  Proof. iIntros "#H !>" (f a w [Hv _]) "Hf Ha Hw". by iApply ("H" with "[//] Hf Ha Hw"). Qed.
End Application.

(* The logical frame owns all of its roots. A binding that also needs
   physical array storage can use the vector_spec export separately. *)
Section Rooted.
  Context `{Countable Id, !objectsG Σ Id} {W Key Slot E : Type}.
  Variable γ : object_names.
  Variable m : vector_model W Id Key Slot E.
  Variable rest : W -> option E -> iProp Σ.
  Local Notation runtime := (vector_runtime γ (heap_of m) rest).
  Local Notation empty := (λ _ : list Id, (emp%I : iProp Σ)).
  Variable entry : binding Σ (Id * option Id * vector_args Id) (api_result Id E).

  Definition vector_entry_at names :=
    reindex_binding entry (λ a : Id * vector_args Id, (a.1,names,a.2)).

  Theorem rooted_vector_entries kind :
    vector_spec m runtime (rooted_receiver γ) (rooted_parameters γ empty)
      kind (rooted_binding γ entry) ⊣⊢
    (□ ∀ names, flat_vector_spec m runtime (root γ) names kind (vector_entry_at names))%I.
  Proof.
    iSplit.
    - iIntros "#Hspec !>" (names). iIntros "!>" (f a w Hready) "Hf Ha Hw".
      iPoseProof ("Hspec" $! f (names,a) f names a w with "[//] [Hf] [Ha] Hw") as "Hrun";
        [by iFrame|by iFrame|].
      iApply (run_wand entry with "Hrun"). iIntros (out) "[Hv H]".
      iDestruct "H" as (after Hstep) "[[[_ Hf] (_ & Ha & _)] Hw]". iExists after. by iFrame.
    - iIntros "#Hspec !>" (h fr f names a w Hready) "[-> Hf] (-> & Ha & _) Hw".
      iPoseProof ("Hspec" $! names f a w with "[//] Hf Ha Hw") as "Hrun".
      iApply (run_wand entry with "Hrun"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "[(Hf & Ha & $) Hw]". iExists after. by iFrame.
  Qed.
End Rooted.
