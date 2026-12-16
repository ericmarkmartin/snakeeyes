From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram CacheProfile
  HookProgram.
From SnakeEyes.Iris Require Import Contract Loan ScalarLoan Ownership OperatorPhase
  RegisteredReply RegisteredStorage RegisteredError CacheTable HookBody HookCall
  HookFrame HookFetch Realization CountedTransition.

Section Assembly.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Variable pool : object_heap Id.
  Local Notation p := (cache_ops c).
  Local Notation src := (origin c).
  Local Notation m := (HookProgram.counted c).
  Local Notation valid := (RegisteredReply.ready pool).
  Local Notation reportable := (RegisteredError.ready pool).

  (* No freshness or non-aliasing side condition. The post-hook lookup
     runs only the basic table operations, with no initialization check. *)
  Definition supported :=
    valid Some (λ _ : unit,empty_list c) ∧
    valid Some (initial src) ∧ valid Some (follow src) ∧
    valid Some (get_item c) ∧ valid Some (get_attr c) ∧ reportable (replace_error c) ∧
    valid Some (request c) ∧ (∀ s, live pool (mapping p s)) ∧
    (∀ direct, valid id (query p direct)) ∧ reportable (HookProgram.missing_key c).

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation current := (registered γ pool η).
  Local Notation hold := (root γ).
  Local Notation dec := (drop p γ pool η).
  Local Notation reply f := (answer γ pool η Some f).
  Local Notation error f := (report γ pool η f).
  Local Notation direct := (lookup p γ pool η).
  Local Notation table := (read_table (profile p) (opened p γ pool η) (capture p γ pool η)
    (direct true) (direct false) dec).

  Definition services : entries Σ Id Id := {|
    create_from := reply (λ _ : unit,empty_list c);
    environment := HookFrame.entry (order src) (reply (initial src)) (reply (follow src)) dec;
    lookup_hook := HookFetch.entry current (λ w,is_dict c w.1)
      (reply (get_item c)) (reply (get_attr c)) (error (replace_error c) id);
    dispatch := reply (request c);
    read_module := table;
    missing_key := error (HookProgram.missing_key c) Raised;
    dispose := dec
  |}.

  Theorem supplied : supported -> ⊢ primitives m current hold services.
  Proof.
    intros (Hl & Hfirst & Hsecond & Hi & Ha & Hr & Hcall & Hmap & Hquery & Hmiss).
    iSplit; first iApply (implement_reply γ pool η _ _ scalar Hl).
    iSplit.
    - iApply (implement_pair (order src) current scalar hold
        (reply (initial src)) (reply (follow src)) dec).
      + iApply (implement_reply γ pool η _ _ scalar Hfirst).
      + iApply (implement_reply γ pool η _ _ hold Hsecond).
      + iApply (drop_ok p γ pool η).
    - iSplit.
      + iApply (implement_fetch current hold (λ w,is_dict c w.1)
          (reply (get_item c)) (reply (get_attr c)) (error (replace_error c) id)).
        * iApply (implement_reply γ pool η _ _ hold Hi).
        * iApply (implement_reply γ pool η _ _ hold Ha).
        * iApply (diagnose γ pool η hold _ _ Hr).
      + iSplit; first iApply (implement_reply γ pool η _ _ (borrowed hold) Hcall).
        iSplit.
        * iApply (implement_find_open (profile p) (opened p γ pool η) hold
            (capture p γ pool η) (direct true) (direct false) dec current).
          -- iApply (capture_ok p γ pool η Hmap).
          -- iApply (route_ok p γ pool η true (Hquery true)).
          -- iApply (route_ok p γ pool η false (Hquery false)).
          -- iApply (drop_ok p γ pool η).
        * iSplit; [iApply (reject_ok γ pool η hold hold _ Hmiss)|iApply (drop_ok p γ pool η)].
  Qed.

  Lemma realize_services : realizable_entries services.
  Proof.
    unfold realizable_entries. repeat apply conj.
    - apply realize_answer.
    - apply realize_pair; [apply realize_answer|apply realize_answer|apply realize_counted].
    - apply realize_fetch; [apply realize_answer|apply realize_answer|apply realize_report].
    - apply realize_answer.
    - apply realize_table; [apply realize_counted|apply realize_answer|
        apply realize_answer|apply realize_counted].
    - apply realize_report.
    - apply realize_counted.
  Qed.
End Assembly.
