From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Calls Methods VectorArguments VectorCall.
From SnakeEyes.Iris Require Import Contract Effects Calls Ownership Methods VectorArguments.

Section Entries.
  Context {Σ : gFunctors} {W Key Slot E Handle Frame : Type} `{Countable Id}.
  Variable m : vector_model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : Handle -> Id -> iProp Σ.
  Variable parameters : vector_entry -> Frame -> option Id -> vector_args Id -> iProp Σ.

  (* Physical packing is up to the binding. The same frame must be
     available after either exit, even if the callback raised. *)
  Definition vector_spec kind (entry : binding Σ (Handle * Frame) (api_result Id E)) : iProp Σ :=
    (□ ∀ h frame f names a w, ⌜ready m kind w f names a⌝ -∗
       receiver h f -∗ parameters kind frame names a -∗ runtime w None -∗
       run_effect runtime entry (h,frame) (perform m kind f a) w
         (λ _ _, receiver h f ∗ parameters kind frame names a))%I.

  Lemma run_known_method entry h frame name names x a w f unbound mid :
    let input := VectorArgs (x :: vector_positional a) (vector_keywords a) in
    ready m MethodEntry w name names input ->
    lookup_method m x name w (Returned (f, unbound)) mid ->
    (forall r s, lookup_method m x name w r s -> r = Returned (f, unbound) /\ s = mid) ->
    vector_spec MethodEntry entry -∗ receiver h name -∗ parameters MethodEntry frame names input -∗
    runtime w None -∗
    run_effect runtime entry (h,frame) (perform m MethodEntry name input) w
      (λ out after, receiver h name ∗ parameters MethodEntry frame names input ∗
        ⌜exists last, direct m f (if unbound then input else a) mid out last /\
            drop_target (methods m) (selected_target x (f,unbound)) (pending out) last after⌝)%I.
  Proof.
    iIntros (input Hready Hlookup Hdet) "#Hentry Hname Hargs Hw".
    iPoseProof ("Hentry" with "[//] Hname Hargs Hw") as "H".
    iApply (run_effect_wand with "H"). iIntros (out after Hr) "[$ $]".
    iPureIntro. apply (proj1 (known_target m name x a w f unbound mid out after Hlookup Hdet)).
    by destruct a.
  Qed.
End Entries.

(* A direct interpretation in terms of roots. The success obligation
   belongs to the result of the binding, independent of input aliases. *)
Section Rooted.
  Context {W E Key Slot : Type} `{Countable Id, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable m : vector_model W Id Key Slot E.
  Variable rest : W -> option E -> iProp Σ.
  Variable storage : list Id -> iProp Σ.
  Local Notation runtime := (vector_runtime γ (heap_of m) rest).
  Local Notation result := (api_result Id E).
  Local Notation frame := (option Id * vector_args Id)%type.

  Definition rooted_receiver (h f : Id) := (⌜h = f⌝ ∗ root γ f)%I.
  Definition rooted_parameters (_ : vector_entry) (arg : frame) names a :=
    (⌜arg = (names,a)⌝ ∗ argument_roots γ names a ∗ storage (vector_values a))%I.

  Definition rooted_binding (entry : binding Σ (Id * option Id * vector_args Id) result) :
      binding Σ (Id * frame) result.
  Proof.
    refine {| run := λ p Φ, run entry (p.1,p.2.1,p.2.2)
      (λ out, success_refs (root γ) out ∗ Φ out)%I |}.
    iIntros (p Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (out) "[$ H]". by iApply "Hk".
  Defined.

  Theorem rooted_call_equiv entry :
    vector_spec m runtime rooted_receiver rooted_parameters FunctionEntry (rooted_binding entry) ⊣⊢
    vector_call_spec γ (heap_of m) rest (name_key m) (direct m) storage entry.
  Proof.
    iSplit.
    - iIntros "#Hspec !>" (f names a w Hok) "Hf Ha Hs Hw".
      iPoseProof ("Hspec" $! f (names,a) f names a w with "[] [Hf] [Ha Hs] Hw") as "Hrun";
        [done|by iFrame|by iFrame|].
      iApply (run_wand entry with "Hrun"). iIntros (out) "[Hout H]".
      iDestruct "H" as (after Hstep) "[[[_ Hf] (_ & Ha & Hs)] Hw]".
      iExists after. by iFrame.
    - iIntros "#Hspec !>" (h fr f names a w [Hok _]) "[-> Hf] (-> & Ha & Hs) Hw".
      iPoseProof ("Hspec" $! f names a w with "[//] Hf Ha Hs Hw") as "Hrun".
      iApply (run_wand entry with "Hrun"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "[(Hf & Ha & Hs & $) Hw]".
      iExists after. by iFrame.
  Qed.
End Rooted.

(* PyVectorcall_Call takes a tuple and optional dictionary. Its caller
   must know the target has a vectorcall entry. *)
Section Packed.
  Context {Σ : gFunctors} {W Id H E : Type}.
  Variable m : call_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> Id -> iProp Σ.
  Variable optional : H -> option Id -> iProp Σ.

  Definition packed_spec (entry : binding Σ (H * H * H) (api_result Id E)) :=
    (□ ∀ p q r f args kwargs w, ⌜dispatch m w f = VectorCall⌝ -∗
       ⌜tuple_args m w args⌝ -∗ ⌜optional_input (dict_args m w) kwargs⌝ -∗
       receiver p f -∗ receiver q args -∗ optional r kwargs -∗ runtime w None -∗
       run entry (p,q,r) (λ out, receiver p f ∗ receiver q args ∗ optional r kwargs ∗
         callback_post m runtime f (Some args) kwargs w out))%I.

  Lemma restrict_kwargs entry :
    generic_kwargs_spec m runtime receiver optional entry -∗ packed_spec entry.
  Proof.
    iIntros "#Hspec !>" (p q r f args kwargs w _ Htuple Hdict) "Hf Ha Hk Hw".
    iApply ("Hspec" $! p q r f args kwargs w with "[//] [//] Hf Ha Hk Hw").
  Qed.
End Packed.
