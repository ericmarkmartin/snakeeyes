From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Methods VectorArguments VectorCall
  VectorForward ForwardCall.
From SnakeEyes.Iris Require Import Contract Effects Argument Ownership Methods ItemCalls
  OperatorPhase MethodLookup CallDispatch VectorArguments.

Definition vector_refs {Σ : gFunctors} {Id} (hold : Id -> iProp Σ) names (a : vector_args Id) :=
  ([∗ list] x ∈ vector_members names a, hold x)%I.

Section Frame.
  Context {Σ : gFunctors} {Id : Type}.
  Variable hold : Id -> iProp Σ.
  Variable names : option Id.

  Lemma input_refs x a :
    vector_refs hold names (method_input x a) ⊣⊢ hold x ∗ vector_refs hold names a.
  Proof. by rewrite /vector_refs input_members big_sepL_cons. Qed.

  (* Skipping a receiver keeps its loan outside the nested call.
     Passing it onward uses its existing place in the vector. *)
  Definition skipped_ref (x : Id) (found : Id * bool) :=
    (if found.2 then emp else hold x)%I.

  Lemma pass_receiver x a found :
    vector_refs hold names (method_input x a) ⊣⊢
      skipped_ref x found ∗ vector_refs hold names (forwarded_args x a found).
  Proof.
    rewrite forwarded_shape /skipped_ref. destruct found as [f []]; first by rewrite left_id.
    apply input_refs.
  Qed.
End Frame.

Section Forward.
  Context {Σ : gFunctors} `{Countable Id} {W Key Slot E : Type}.
  Variable m : vector_model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable names : option Id.
  Local Notation frame := (vector_refs hold names).
  Local Notation result := (api_result Id E).
  Local Notation answer := (api_result (Id * bool) E).
  Local Notation entry := (binding Σ (Id * vector_args Id) result).
  Local Notation refs := (success_refs hold).
  Local Notation method_ok := (λ w name, ready m MethodEntry w name names).
  Local Notation function_ok := (λ w f, ready m FunctionEntry w f names).
  Local Notation found := (found_ref hold).
  Local Notation target := (λ t, hold (method_function t)).
  Variable lookup : binding Σ (Id * Id) answer.
  Variable call : entry.
  Variable drop : binding Σ (method_target Id) unit.
  Local Notation lookup_spec := (item_call_spec runtime hold hold found (lookup_method m) lookup).
  Local Notation service action := (guarded_call_spec runtime hold frame function_ok action call).
  Local Notation drop_spec := (target_drop_spec (methods m) runtime target drop).

  Definition forward_binding x a :=
    cleanup_binding (reindex_binding call (λ p, (p.1,forwarded_args x a p)))
      (reindex_binding drop (selected_target x)).

  Lemma run_forward_with (action : Id -> vector_args Id -> effect W Id E) x a p w :
    ready m FunctionEntry w p.1 names (forwarded_args x a p) ->
    service action -∗ drop_spec -∗ found p -∗ frame (method_input x a) -∗ runtime w None -∗
    run_effect runtime (forward_binding x a) p (pass_target m action x a p) w
      (λ out _, frame (method_input x a) ∗ refs out).
  Proof.
    iIntros (Hready) "#Hcall #Hdrop Hf Ha Hw".
    iEval (rewrite (pass_receiver hold names x a p)) in "Ha". iDestruct "Ha" as "[Hkeep Ha]".
    iPoseProof ("Hcall" $! p.1 (forwarded_args x a p) w with "[//] Hf Ha Hw") as "H".
    iApply (run_wand call with "H"). iIntros (out) "H".
    iDestruct "H" as (mid Hstep) "[(Hf & Ha & Hv) Hw]".
    iPoseProof ("Hdrop" $! (selected_target x p) (pending out) mid with "Hf Hw") as "H".
    iApply (run_wand drop with "H"). iIntros (_) "H".
    iDestruct "H" as (after Hrelease) "Hw". iExists after. rewrite (pass_receiver hold names x a p).
    iFrame. iPureIntro. by exists mid.
  Qed.

  (* Only lookup occurs between the initial readiness check and
     forwarding. Re-establish validity for the exact new world. *)
  Definition reentry_spec : iProp Σ :=
    (□ ∀ name x a w p mid, ⌜ready m MethodEntry w name names (method_input x a)⌝ -∗
      ⌜lookup_method m x name w (Returned p) mid⌝ -∗
      frame (method_input x a) -∗ runtime mid None -∗
      ⌜ready m FunctionEntry mid p.1 names (forwarded_args x a p)⌝)%I.

  Definition named_binding : entry.
  Proof.
    refine {| run := λ arg Φ, match vector_positional arg.2 with
    | [] => False%I
    | x :: xs => run (chain_binding lookup
        (forward_binding x (VectorArgs xs (vector_keywords arg.2)))) (x,arg.1) Φ
    end |}.
    iIntros ([name [xs kw]] Φ Ψ) "H Hk". destruct xs as [|x xs]; first done.
    by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_with_lookup (action : Id -> vector_args Id -> effect W Id E) :
    lookup_spec -∗ service action -∗ drop_spec -∗ reentry_spec -∗
    guarded_call_spec runtime hold frame method_ok (with_lookup m action) named_binding.
  Proof.
    iIntros "#Hlookup #Hcall #Hdrop #Hreenter !>" (name [xs kw] w Hready) "Hname Ha Hw".
    destruct xs as [|x xs].
    { destruct Hready as [_ [_ Hbad]]. done. }
    set (a := VectorArgs xs kw).
    iAssert (frame (method_input x a)) with "[Ha]" as "Ha"; first by iExact "Ha".
    iEval (rewrite input_refs) in "Ha". iDestruct "Ha" as "[Hx Ha]".
    iPoseProof ("Hlookup" $! x name w with "Hx Hname Hw") as "H".
    iPoseProof (run_effect_frame with "Ha H") as "H".
    iApply (run_chain runtime lookup (forward_binding x a) (x,name)
      (lookup_method m x name) (pass_target m action x a) w
      (λ out _, frame a ∗ hold x ∗ hold name ∗ success_refs found out)%I
      (λ out _, hold name ∗ frame (method_input x a) ∗ refs out)%I with "H []").
    - iIntros (e mid _) "(Ha & Hx & Hname & _)". rewrite input_refs. by iFrame.
    - iIntros (p mid Hstep) "(Ha & Hx & Hname & Hf) Hw".
      iAssert (frame (method_input x a)) with "[Ha Hx]" as "Ha"; first by rewrite input_refs; iFrame.
      iDestruct ("Hreenter" $! name x a w p mid with "[//] [//] Ha Hw") as %Hvalid.
      iApply (run_effect_frame with "Hname").
      iApply (run_forward_with action _ _ _ _ Hvalid with "Hcall Hdrop Hf Ha Hw").
  Qed.

  (* Ordinary vectorcall is the special case with no extra work
     between lookup and invocation. *)
  Lemma run_forward x a p w :
    ready m FunctionEntry w p.1 names (forwarded_args x a p) ->
    service (direct m) -∗ drop_spec -∗ found p -∗ frame (method_input x a) -∗ runtime w None -∗
    run_effect runtime (forward_binding x a) p (forward m x a p) w
      (λ out _, frame (method_input x a) ∗ refs out).
  Proof. exact (run_forward_with (direct m) x a p w). Qed.

  Lemma implement_forward :
    lookup_spec -∗ service (direct m) -∗ drop_spec -∗ reentry_spec -∗
    guarded_call_spec runtime hold frame method_ok (perform m MethodEntry) named_binding.
  Proof. exact (implement_with_lookup (direct m)). Qed.
End Forward.

Section Graph.
  Context `{Countable Id, !objectsG Σ Id} {W Key Slot E : Type}.
  Variable γ : object_names.
  Variable m : vector_model W Id Key Slot E.
  Variable rest : W -> option E -> iProp Σ.
  Local Notation runtime := (vector_runtime γ (heap_of m) rest).

  Lemma graph_reentry names :
    lookup_preserves_names m names -> ⊢ reentry_spec m runtime (root γ) names.
  Proof.
    intros Hstable. iIntros "!>" (name x a w p mid Hready Hlookup) "Ha Hw".
    iDestruct (vector_members_live γ (heap_of m) rest mid None names (method_input x a)
      with "Hw Ha") as %Hlive. iPureIntro.
    exact (method_can_forward _ _ _ _ _ _ _ _ Hstable Hready Hlookup Hlive).
  Qed.

  Lemma positional_reentry : ⊢ reentry_spec m runtime (root γ) None.
  Proof. apply graph_reentry, positional_stability. Qed.
End Graph.
