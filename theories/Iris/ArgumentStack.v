From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods VectorArguments VectorCall
  StackCall ArgumentStack.
From SnakeEyes.Iris Require Import Contract Effects Bind Ownership Methods ItemCalls CallDispatch
  VectorArguments VectorForward MethodLookup VectorDispatch StackReserve Realization RealizeEffects.

Section Calls.
  Context {Σ : gFunctors} {W Key Slot E : Type} `{Countable Id}.
  Variable v : vector_model W Id Key Slot E.
  Variable mem : stack_memory W E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable area : nat -> iProp Σ.
  Variable buf : buffers Σ E.
  Local Notation frame := (vector_refs hold None).
  Local Notation entry := (binding Σ (Id * vector_args Id) (api_result Id E)).
  Variable call : entry.

  (* This hook checks the positional values in the world in which
     invocation actually starts, after any successful allocation. *)
  Definition reserve_reentry : iProp Σ :=
    (□ ∀ f a w mid, ⌜ready v FunctionEntry w f None a⌝ -∗
      ⌜reserve mem (positional_count a) w (Returned tt) mid⌝ -∗
      frame a -∗ runtime mid None -∗ ⌜ready v FunctionEntry mid f None a⌝)%I.

  Definition stack_service kind :=
    guarded_call_spec runtime hold frame (λ w f, ready v kind w f None) (route v mem kind).

  Definition buffer_call : entry :=
    dispatch (λ p, start buf (positional_count p.2) (invoke call p finish)).

  Theorem implement_buffer :
    acquire_spec mem runtime area buf -∗ free_spec mem runtime area buf -∗
    reserve_reentry -∗ flat_vector_spec v runtime hold None FunctionEntry call -∗
    stack_service FunctionEntry buffer_call.
  Proof.
    iIntros "#Hget #Hfree #Hreenter #Hcall !>" (f a w Hready) "Hf Ha Hw".
    rewrite /buffer_call /dispatch /run_effect /= /buffered /using_area /start.
    case_bool_decide as Hlocal.
    - by iApply ("Hcall" $! f a w with "[//] Hf Ha Hw").
    - iPoseProof ("Hget" $! (positional_count a) w with "[] Hw") as "H"; first by iPureIntro; lia.
      iApply (run_wand (acquire buf) with "H"). iIntros (allocation) "H".
      iDestruct "H" as (mid Halloc) "[Harea Hw]". destruct allocation as [[]|e].
      + iDestruct ("Hreenter" $! f a w mid with "[//] [//] Ha Hw") as %Hmid.
        iPoseProof ("Hcall" $! f a mid with "[//] Hf Ha Hw") as "H".
        iApply (run_wand call with "H"). iIntros (out) "H".
        iDestruct "H" as (last Hstep) "[Hrefs Hw]".
        iApply (run_wand (return_area buf) with "(Hfree Harea Hw)"). iIntros (_) "H".
        iDestruct "H" as (final Hfree) "Hw". iExists final. iFrame.
        iPureIntro. exists (Returned tt),mid. split; first done. by exists last.
      + iExists mid. iFrame "Hf Ha Hw". iPureIntro. exists (Raised e),mid. done.
  Qed.

  Variable lookup : binding Σ (Id * Id) (api_result (Id * bool) E).
  Variable drop : binding Σ (method_target Id) unit.
  Definition method_call := named_binding lookup buffer_call drop.

  (* The lookup proof passes on the receiver exactly when the returned
     flag requests it. Its cleanup still runs on reservation failure. *)
  Theorem implement_method :
    item_call_spec runtime hold hold (found_ref hold) (lookup_method v) lookup -∗
    stack_service FunctionEntry buffer_call -∗
    target_drop_spec (methods v) runtime (λ t, hold (method_function t)) drop -∗
    reentry_spec v runtime hold None -∗ stack_service MethodEntry method_call.
  Proof. exact (implement_with_lookup v runtime hold None lookup buffer_call drop (buffered v mem)). Qed.

  Lemma realize_buffer :
    realizable (acquire buf) -> realizable (return_area buf) ->
    realizable call -> realizable buffer_call.
  Proof.
    intros Hget Hfree Hcall p Φ. rewrite /buffer_call /dispatch /= /start.
    case_bool_decide; first apply Hcall.
    iIntros "H". iMod (Hget _ _ with "H") as ([[]|e]) "H".
    - iMod (Hcall _ _ with "H") as (out) "H".
      iMod (Hfree _ _ with "H") as (_) "H". by iExists out.
    - by iExists (Raised e).
  Qed.

  Lemma realize_method :
    realizable lookup -> realizable buffer_call -> realizable drop -> realizable method_call.
  Proof.
    intros Hlookup Hcall Hdrop [name [xs kw]] Φ. destruct xs as [|x xs]; first by iIntros "[]".
    iIntros "H". iMod (Hlookup _ _ with "H") as ([found|e]) "H".
    - iMod (Hcall _ _ with "H") as (out) "H".
      iMod (Hdrop _ _ with "H") as (_) "H". by iExists out.
    - by iExists (Raised e).
  Qed.
End Calls.
