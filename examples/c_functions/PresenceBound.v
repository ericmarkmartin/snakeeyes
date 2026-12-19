From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Text Constants Lookup
  BuiltinHasattr Interop.
From SnakeEyes.Iris Require Import Contract Effects Ownership Methods ItemCalls Interop.
From SnakeEyes.CPython Require Import ConstantCode ConstantCounts.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame PairFrame HasattrGuard
  GuardedPair GetterHeap PresenceGraph PresenceLookup PresenceProgram.
From SnakeEyes.Examples.Lookup Require Import Code.
From SnakeEyes.Examples.Constants Require Import Code.
From SnakeEyes.Examples.CFunctions Require Import PresenceClients PresenceInstall
  PresenceCall PresenceConstant PresencePhysical.

Module PresenceBound.
  Section Install.
    Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
    Context {W : Type}.
    Variable strings : text_model W Id Id.
    Variable known : W -> Id -> bool.
    Variable api : expression_runtime W Id.
    Variable constants : constant_model W Id Id.
    Variable model : lookup_model W Id Id.
    Variable γ : object_names.
    Variable heap : W -> object_heap Id.
    Variable ptr : Id -> loc.
    Variable outside : object_heap Id -> Id -> nat.
    Variable rest : W -> option Id -> iProp Σ.
    Variable table : loc.
    Local Notation runtime := (constant_runtime constants γ heap ptr outside rest table).
    Local Notation valid := (GuardedPair.unicode strings).
    Local Notation calls := (GuardedPair.calls strings known api).
    Local Notation hold := (root γ).
    Local Notation args := (Id * list Id)%type.
    Variable guard : binding Σ args (destination Empty_set unit).
    Variable fallback : binding Σ args (api_result Id Id).

    (* Both C wrappers, the presence function, nullable decrement,
       counted release and constant table share the same graph. *)
    Theorem install check get check_api get_api filename bad :
      Hasattr.evidence strings known api constants model ->
      constant_lifetime constants heap ->
      (∀ x w, discard_value model x w w) ->
      resolution calls runtime hold guard -∗
      GuardedPair.on_miss strings known api runtime hold fallback -∗
      fntbl_entry check (impl_client_has_attr_checked check_api) -∗
      PhysicalPresence.services constants model γ heap ptr outside rest table
        valid Attribute check_api -∗
      fntbl_entry get (impl_client_constant get_api) -∗
      fntbl_entry get_api (impl_Py_GetConstant table filename bad) -∗
      item_call_spec runtime hold (positional_refs hold) hold (call_object api)
        (PresenceInstall.optimized constants ptr guard fallback check get).
    Proof.
      intros Hbuiltin Hlife Hsame. iIntros "#Hg #Hmiss #Hcheck Hservices #Hget #Htable".
      iPoseProof (PhysicalPresence.checked _ _ _ _ _ _ _ _ _ Hsame
        with "Hservices") as "#Hp".
      iApply (GuardedPair.install strings known api with "Hg [] Hmiss").
      iApply (CountedPresence.selected constants γ heap ptr outside rest table model valid
        calls (NativeEntry tt) check get check_api get_api filename bad Hlife
        with "Hcheck Hp Hget Htable").
      apply GuardedPair.route. intros w f x n Hf Hn out t.
      by rewrite (Hbuiltin _ _ _ _ Hf Hn).
    Qed.
  End Install.

  Import Watched FieldTest WatchCall PresenceCall.
  Local Open Scope nat_scope.

  Lemma constants_live : constant_lifetime constants heap.
  Proof.
    intros [p log] c. destruct c,p; by exists (SavedGlobalModel.global_plain []).
  Qed.

  Lemma retained x w : discard_value (model true) x w w.
  Proof.
    destruct w as [[] log]; try done.
    change (Snapshot Detached log = discard true x (Snapshot Detached log)).
    unfold discard. cbn [stage]. by repeat case_match.
  Qed.

  (* This concrete case keeps the descriptor in the caller's third
     slot. An escaping getattr and an invalid name both use ordinary
     dispatch. The chosen callee still determines the returned root. *)
  Section Caller.
    Context `{!refinedcG Σ, !objectsG Σ nat}.
    Variable γ : object_names.
    Variable ptr : nat -> loc.
    Variable outside : object_heap nat -> nat -> nat.
    Variable rest : world -> option nat -> iProp Σ.
    Variable table : loc.
    Local Notation runtime := (constant_runtime constants γ heap ptr outside rest table).
    Local Notation hold := (root γ).
    Local Notation guard := (GuardedPair.cached strings is_check initial).
    Variable fallback : binding Σ (nat * list nat) (api_result nat nat).

    Theorem retained_frame check get check_api get_api filename bad p :
      GuardedPair.on_miss strings is_check (api true) runtime hold fallback -∗
      fntbl_entry check (impl_client_has_attr_checked check_api) -∗
      PhysicalPresence.services constants (model true) γ heap ptr outside rest table
        (GuardedPair.unicode strings) Attribute check_api -∗
      fntbl_entry get (impl_client_constant get_api) -∗
      fntbl_entry get_api (impl_Py_GetConstant table filename bad) -∗
      hold 25 -∗ positional_refs hold (inputs p true) -∗ runtime initial None -∗
      run (implementation ptr fallback check get) (target p,[2;name p]) (λ out,
        ⌜out = reply p ∧ frame_execution frame (api true) (inputs p true)
          initial out (final p true)⌝ ∗
        hold 25 ∗ positional_refs hold (inputs p true) ∗ success_refs hold out ∗
        runtime (final p true) (pending out)).
    Proof.
      iIntros "#Hmiss #Hcheck Hservices #Hget #Htable Hcode Hargs Hw".
      iPoseProof (install strings is_check (api true) constants (model true)
        γ heap ptr outside rest table guard fallback check get check_api get_api filename bad
        (check_evidence true) constants_live retained
        with "[] Hmiss Hcheck Hservices Hget Htable") as "#H".
      { iApply GuardedPair.cached_guard. by intros. }
      iPoseProof (PairFrame.execute 25 (api true) runtime hold _ (name p) (target p) 14 2 initial
        with "H Hcode Hargs Hw") as "Hrun".
      iApply (run_wand with "Hrun"). iIntros (out) "Hout".
      iDestruct "Hout" as (t Hstep) "((Hcode & Hargs & Hret) & Hw)".
      have [Hr Ht] := proj1 (result_at p true out t) Hstep. subst t.
      iFrame. by iPureIntro.
    Qed.
  End Caller.
End PresenceBound.
