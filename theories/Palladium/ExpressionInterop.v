From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Lookup Interop.
From SnakeEyes.Iris Require Import Contract Effects Ownership RootList Size Methods ItemCalls Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionMachine
  ExpressionOwnership ExpressionBoundary.

(* These bindings select the current runtime's relation. They make no
   assumption about how an actual native or Python frame is entered. *)
Section Bindings.
  Context {W Id Frame Native : Type} `{!ghost_varG Σ (machine_state W Id)}.
  Variable m : call_semantics W Id Id Frame Native.
  Variable read : Id -> Id -> effect W Id Id.

  Definition call_entry δ :=
    operation_entry (Σ := Σ) (λ a : Id * list Id, call m a.1 a.2) δ.
  Definition attribute_entry δ :=
    operation_entry (Σ := Σ) (λ a : Id * Id, read a.1 a.2) δ.
End Bindings.

Lemma as_objects_values {Id} (xs : list Id) :
  as_objects (ObjectValue <$> xs) = Some xs.
Proof. induction xs; first done. rewrite fmap_cons /= IHxs. done. Qed.

Lemma ordered_roots {Id} (xs : list Id) :
  stack_roots (rev (ObjectValue <$> xs)) = rev xs.
Proof.
  induction xs as [|x xs IH]; first done. rewrite fmap_cons /= stack_roots_app IH. done.
Qed.

Section Calls.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation runtime := (graph_runtime heap γ id extra).
  Local Notation hold := (root γ).
  Local Notation refs := (list_roots γ).
  Local Notation supports := (supports_expression γ heap (private_roots extra)).
  Local Notation state δ := (physical δ runtime).
  Variable api : expression_runtime W Id.
  Variable table : pools Id.
  Variable inputs : list (datum Id).

  Context {Frame Native : Type}.
  Variable m : call_semantics W Id Id Frame Native.

  (* Supply the actual callable and all evaluated arguments to the
     positional contract. The order in the temporary stack is reversed,
     but each occurrence, including repeated aliases, is lent once. *)
  Definition call_at f xs w :=
    ∀ δ, hold f -∗ refs xs -∗ state δ w None -∗
      run_effect (state δ) (call_entry m δ) (f,xs) (call m f xs) w
        (λ out _, hold f ∗ refs xs ∗ success_refs hold out).

  Lemma supports_call_at f xs rest w :
    call_at f xs w ->
    ⊢ supports (rev (f :: xs) ++ rest) w (lift_value ObjectValue (call m f xs)).
  Proof.
    intros Hcall. apply (support_from_entry γ heap extra (Id * list Id)%type
      (λ a, call m a.1 a.2) (f :: xs) rest (f,xs) w).
    iIntros (δ) "Hargs Hw".
    iEval (rewrite list_roots_cons) in "Hargs". iDestruct "Hargs" as "[Hf Hargs]".
    iPoseProof (Hcall δ with "Hf Hargs Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Ha) "((Hf & Hargs & Hresult) & Hw)".
    iExists after. rewrite list_roots_cons. by iFrame.
  Qed.

  Lemma use_call_spec f xs w :
    (∀ δ, ⊢ call_spec m (state δ) hold (call_entry m δ)) ->
    call_at f xs w.
  Proof.
    iIntros (Hcall δ) "Hf Hargs Hw". iPoseProof (Hcall δ) as "#H".
    by iApply ("H" with "Hf Hargs Hw").
  Qed.

  (* A specialized client can prove just the selected case. It owes
     progress and support for every outcome of that case. *)
  Lemma use_body_spec k f xs w :
    resolve m f xs w = k ->
    (∀ δ, ⊢ body_spec m (state δ) hold k (call_entry m δ)) ->
    call_at f xs w.
  Proof.
    iIntros (Hk Hbody δ) "Hf Hargs Hw". iPoseProof (Hbody δ) as "#H".
    rewrite /run_effect (call_selected _ _ _ _ _ Hk).
    by iApply ("H" with "[//] Hf Hargs Hw").
  Qed.

  Theorem supports_call_spec f xs rest w :
    (∀ δ, ⊢ call_spec m (state δ) hold (call_entry m δ)) ->
    ⊢ supports (rev (f :: xs) ++ rest) w (lift_value ObjectValue (call m f xs)).
  Proof. intros Hfull. by apply supports_call_at, use_call_spec. Qed.

  Theorem supports_invoke_at f xs stack w :
    call_object api = call m -> call_at f xs w ->
    let current := rev (ObjectValue <$> (f :: xs)) ++ stack in
    ⊢ supports (active_roots table inputs current) w
      (instruction_effect api table inputs (InvokeObject (length xs)) current).
  Proof.
    intros Hapi Hcall current.
    have Harity : arity (InvokeObject (length xs)) = length (ObjectValue <$> (f :: xs))
      by rewrite length_fmap.
    rewrite /current (proj1 (instruction_inputs api table inputs _ _ _ Harity))
      /active_roots stack_roots_app ordered_roots -app_assoc fmap_cons.
    cbn [perform]. rewrite /call_effect as_objects_values Hapi.
    by apply supports_call_at.
  Qed.

  Corollary supports_invoke f xs stack w :
    call_object api = call m ->
    (∀ δ, ⊢ call_spec m (state δ) hold (call_entry m δ)) ->
    let current := rev (ObjectValue <$> (f :: xs)) ++ stack in
    ⊢ supports (active_roots table inputs current) w
      (instruction_effect api table inputs (InvokeObject (length xs)) current).
  Proof.
    intros Hapi Hcall. apply supports_invoke_at; first done.
    by apply use_call_spec.
  Qed.

  (* The same bridge applies to GetAttr, including descriptors and
     fallback hooks. A name has its own loan, even if x = name. *)
  Theorem supports_attribute x name stack w :
    (∀ δ, ⊢ item_call_spec (state δ) hold hold hold (lookup_field api)
      (attribute_entry (lookup_field api) δ)) ->
    let current := ObjectValue name :: ObjectValue x :: stack in
    ⊢ supports (active_roots table inputs current) w
      (instruction_effect api table inputs LookupAttribute current).
  Proof.
    intros Hlookup current.
    apply (support_from_entry γ heap extra (Id * Id)%type
      (λ a, lookup_field api a.1 a.2) [x;name] (active_roots table inputs stack) (x,name) w).
    iIntros (δ) "Hargs Hw". iPoseProof (Hlookup δ) as "#Hlookup".
    iEval (rewrite /list_roots big_sepL_cons big_sepL_singleton) in "Hargs".
    iDestruct "Hargs" as "[Hx Hname]".
    iPoseProof ("Hlookup" with "Hx Hname Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Ha) "((Hx & Hname & Hresult) & Hw)".
    iExists after. rewrite /list_roots big_sepL_cons big_sepL_singleton. by iFrame.
  Qed.
End Calls.
