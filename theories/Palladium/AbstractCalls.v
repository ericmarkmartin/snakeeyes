From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length BuilderProfile.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage SequenceClear.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences
  Length Retention Analysis Infer Refinement.

Section Effects.
  Context `{Countable Id}.
  Variable fault x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Variable items : list Id.
  Variable w : sequence_state Id.

  (* Separate writes to the object graph from changes to dispatch.
     Only the second and third constructors consume a write permission. *)
  Inductive payload_change : list Id -> sequence_world Id -> Prop :=
    | NoChange : payload_change items (storage w)
    | SelfEdge : family = ListPayload ->
        payload_change (items ++ [x])
          (put_payload (storage w) x header (Published ListPayload (items ++ [x])))
    | Emptied : family = ListPayload ->
        payload_change [] (put_payload (storage w) x header (Published ListPayload [])).

  Hypothesis valid : consistent (storage w).
  Hypothesis row : payloads (storage w) !! x = Some (header,Published family items).

  Lemma call_progress f :
    allowed family f = true -> enabled (hook_action fault f) x w.
  Proof.
    intros Hallowed. destruct f.
    - by exists (Returned tt), w.
    - by exists (Returned tt), (install_slot w x slot).
    - by exists (Returned tt), w.
    - destruct family; last discriminate.
      by exists (Returned tt), (append_self w x header items), header, items.
    - by exists (Raised fault), w.
    - destruct family; last discriminate.
      by exists (Returned tt), (clear_payload w x header), header, items.
    - exists (Returned tt), w. split; last done. exact (ex_intro _ _ (valid _ _ _ row)).
    - exists (Returned tt), w. split; last done. by left.
    - destruct family; last discriminate.
      exists (Raised fault), w, header, items. split; first done. by right.
  Qed.

  Lemma call_change mode f k out after :
    slot_evidence w (sequence_class header) k ->
    hook_action fault f x w out after ->
    match out with
    | Returned _ =>
        payload_change (next_items f x items) (storage after) ∧
        slot_evidence after (sequence_class header) (slot_after mode f k)
    | Raised e => may_raise f = true ∧ e = fault ∧ after = w
    end.
  Proof.
    intros Hslot. destruct f.
    - intros [-> ->]. split; [constructor|by destruct mode].
    - intros [-> ->].
      destruct (install_effect w x header family items slot valid row) as [Hs Hk].
      rewrite Hs. split; [constructor|by destruct mode].
    - intros [-> Hs]. rewrite Hs. split; [constructor|by destruct mode].
    - intros (h & ys & Hy & -> & ->). rewrite row in Hy. injection Hy as <- -> <-.
      split; [by apply SelfEdge|by destruct mode].
    - by intros [-> ->].
    - intros (h & ys & Hy & -> & ->). rewrite row in Hy. injection Hy as <- -> <-.
      split; [by apply Emptied|by destruct mode].
    - intros [_ [-> ->]]. split; [constructor|by destruct mode].
    - intros [[-> | ->] ->]; last done. split; [constructor|by destruct mode].
    - intros (h & ys & Hy & cases). rewrite row in Hy. injection Hy as <- -> <-.
      destruct cases as [[-> ->]|[-> ->]]; last done.
      split; [by apply SelfEdge|by destruct mode].
  Qed.
End Effects.


Section Calls.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable x : Id.
  Variable header : sequence_header Id.
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation env := (environment Σ (sequence_state Id) Id).
  Implicit Types (family : array_kind) (items : list Id) (w : sequence_state Id)
    (info : facts) (d : nat).

  (* The analyzer tracks a single alias class. The frame keeps one
     root per local, but just one permission for its published row. *)
  Fixpoint alias_context d family items info : env :=
    match d with
    | O => initial γ η x header family items (known_slot info)
    | S n => (x,unknown) :: alias_context n family items info
    end.

  Lemma alias_index d family items info i :
    (i < S d)%nat -> names (alias_context d family items info) !! i = Some x.
  Proof.
    induction d in i |- *; destruct i; simpl; try done; try lia.
    intros Hi. apply IHd. lia.
  Qed.

  Lemma alias_identities d family items info ys other :
    names (alias_context d family items info) = names (alias_context d family ys other).
  Proof. induction d; first done. simpl. by rewrite IHd. Qed.

  Lemma alias_permission d family items info w :
    evidence (alias_context d family items info) w ⊣⊢
    published γ η x 1 header family items ∗
      ⌜slot_evidence w (sequence_class header) (known_slot info)⌝.
  Proof.
    induction d.
    - by rewrite /alias_context /initial /evidence big_sepL_singleton.
    - by rewrite -IHd /evidence /= left_id.
  Qed.

  Lemma update_payload family items w ys after rs :
    payload_change x header family items w ys after ->
    root γ x -∗ sequence_store γ η (storage w) rs -∗
    published γ η x 1 header family items ==∗
    root γ x ∗ sequence_store γ η after rs ∗ published γ η x 1 header family ys.
  Proof.
    iIntros (Hchange) "Hx Hs Hpub". destruct Hchange as [| -> | -> ].
    - by iFrame.
    - set profile := BuilderProfile (λ _, sequence_class header) (λ _, limit) (λ _, fault) (λ _, fault).
      iMod (append_list (builder_effects profile) γ η (storage w) rs x header items x
        with "Hs Hpub Hx") as "(Hs & Hpub & Hx & _)". by iFrame.
    - iMod (detach_list with "Hs Hpub") as "(Hs & Hpub & Hrefs & _)".
      iMod (finish_items with "Hs Hrefs") as "Hs". by iFrame.
  Qed.

  (* Keep the original row on failure, so a handler can retry. A
     propagating caller can forget it when the frame exits. *)
  Lemma try_abstract mode f d family items info :
    allowed family f = true ->
    operation_typed γ δ objects aux (hook_action fault f)
      (alias_context d family items info) x
      (try_post (alias_context d family (next_items f x items) (update_facts mode f info))
        (λ e, (e,unknown)::alias_context d family items info)
        (negb (always_aborts f) = true) (λ e, e = fault ∧ may_raise f = true)).
  Proof.
    intros Hallowed. apply typed_by_update. iIntros (w) "Hx Hw Henv".
    iEval (rewrite alias_permission) in "Henv". iDestruct "Henv" as "[Hpub %Hslot]".
    iDestruct (observe_sequence with "Hw Hpub") as %[Hvalid Hrow].
    iSplit. { iPureIntro. by eapply call_progress. }
    iIntros (out after Hstep).
    have Hchange := call_change fault x header family items w Hvalid Hrow
      mode f _ out after Hslot Hstep.
    destruct out as [[]|e].
    - have Hsuccess : negb (always_aborts f) = true.
      { destruct f; try done. by destruct Hstep. }
      destruct Hchange as [Hchange Hafter].
      iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "(Hs & Hfault & _)".
      iMod (update_payload _ _ _ _ _ _ Hchange with "Hx Hs Hpub") as "(Hx & Hs & Hpub)".
      iModIntro. iFrame "Hx". iSplitL "Hs Hfault".
      + rewrite state_store. iExists rs. by iFrame.
      + rewrite /try_post alias_permission. by iFrame.
    - destruct Hchange as [Hraise [-> ->]]. iMod (raise_fault with "Hw") as "Hw".
      iModIntro. iFrame "Hx Hw".
      have Henv : evidence ((fault,unknown)::alias_context d family items info) w ⊣⊢
          evidence (alias_context d family items info) w by rewrite /evidence big_sepL_cons /= left_id.
      rewrite /try_post Henv alias_permission. by iFrame.
  Qed.

  Lemma call_abstract mode f d family items info result :
    allowed family f = true ->
    operation_typed γ δ objects aux (hook_action fault f)
      (alias_context d family items info) x
      (call_post (alias_context d family (next_items f x items) (update_facts mode f info))
        (observed (admits fault (add_error (may_raise f) result)))).
  Proof.
    intros Hallowed. eapply operation_evidence; [by apply (try_abstract mode)|done|].
    intros w [[]|e]; first by iIntros "[_ $]".
    iIntros "[%Herr _]". destruct Herr as [-> Hraise]. iPureIntro. simpl. by rewrite Hraise.
  Qed.
End Calls.
