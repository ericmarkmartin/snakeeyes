From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Length Indexed IndexDispatch
  SequenceStorage GraphTuple HintExample GraphCollection GraphCollectionAPI GraphIndex
  GraphList GraphSlot GraphSigned.
From SnakeEyes.Iris Require Import Contract Argument Effects Ownership Methods OperatorPhase
  SequenceStorage CountedGraph GraphList GraphListRelease Realization RealizeEffects
  IndexDispatch RealizeIndex GraphMeasure GraphSlot.

(* In a known built-in family the caller can keep the exact external
   root multiset through dispatch. This distinguishes immediate release
   from a finalizer deferred by a previously acquired root. *)
Section Builtin.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable reserve : index_reserve cfg.
  Variable m : Z.
  Variable base : sequence_model (queue_state Id) Id Id m.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation hold := (root γ).
  Local Notation store := (managed cfg γ η δ ζ).
  Local Notation model := (GraphSigned.model cfg reserve m base).
  Local Notation bound k := (measure cfg γ η δ ζ m k).
  Local Notation reject := (refuse cfg γ δ TypeFault).
  Local Notation exact rs := (λ w, store w rs).
  Implicit Types (w : state) (rs : gmultiset Id) (x : Id)
    (h : sequence_header Id) (xs : list Id) (i : Z) (k : array_kind) (v : option Id).

  Section Dispatch.
    Context {X A : Type}.
    Variable op : X -> sequence_action.
    Variable obj : X -> Id.
    Variable call : binding Σ (X * Z) (api_result A Id).

    Definition direct rs k :=
      dispatch model (exact rs) op obj reject call (reindex_binding (bound k) obj).

    Lemma realize_direct rs k : realizable call -> realizable (direct rs k).
    Proof.
      intros Hcall. exact (realize_dispatch model (exact rs) op obj reject call
        (reindex_binding (bound k) obj) (realize_refuse cfg γ δ TypeFault) Hcall
        (realize_reindex (bound k) obj (realize_measure cfg γ η δ ζ m k))).
    Qed.

    Lemma run_direct rs k w a h xs i Φ :
      view cfg w (obj a) = Some (k,h,xs) -> supports_slot k (op a) = true ->
      (Z.of_nat (length xs) <= m)%Z ->
      store w rs None -∗ (store w rs None -∗ run call (a,tuple_index xs i) Φ) -∗
      run (direct rs k) (a,i) Φ.
    Proof.
      iIntros (Hview Hslot Hsize) "Hw Hcall".
      destruct (observed cfg _ _ _ _ _ Hview) as [Hkind Hrow].
      iExists w,None,(index_path model (op a) (obj a) i w). iFrame "Hw".
      iSplit; first done. iIntros "Hw".
      rewrite /index_path. cbn [GraphSigned.model has_action has_seq_length].
      rewrite Hkind Hslot /tuple_index. destruct (i <? 0)%Z; last by iApply "Hcall".
      destruct (count_fits cfg m xs Hsize) as (n & Hn & Hlen).
      iPoseProof (run_measure cfg γ η δ ζ m k w rs (obj a) xs Hrow with "Hw") as "H".
      iApply (run_wand (bound k) with "H"). iIntros (out) "[-> Hw]".
      rewrite Hn. iEval (rewrite -Hlen) in "Hcall". by iApply "Hcall".
    Qed.
  End Dispatch.

  Local Notation read k := (fetch cfg reserve γ η δ ζ k).
  Local Notation answer xs i := (tuple_answer (index_id reserve) (at_index xs (tuple_index xs i))).
  Local Notation added := (with_return (@Some Id)).

  Lemma get rs k w x h xs i :
    view cfg w x = Some (k,h,xs) -> (Z.of_nat (length xs) <= m)%Z ->
    store w rs None ==∗ store w (added rs (answer xs i)) (pending (answer xs i)) ∗
      success_refs hold (answer xs i) ∗
      ⌜sequence_read model x w i (answer xs i) w⌝.
  Proof.
    iIntros (Hview Hsize) "Hw".
    have Hslot : supports_slot k Fetch = true by destruct k.
    have Hrow := proj2 (observed cfg _ _ _ _ _ Hview).
    iAssert (run (direct (λ _, Fetch) id (read k) rs k) (x,i)
      (λ out, ⌜out = answer xs i⌝ ∗ store w (added rs out) (pending out) ∗ success_refs hold out))%I
      with "[Hw]" as "H".
    { iApply (run_direct (λ _, Fetch) id (read k) rs k w x h xs i _ Hview Hslot Hsize
        with "Hw").
      iIntros "Hw". iPoseProof (run_fetch cfg reserve γ η δ ζ k w rs x xs (tuple_index xs i)
        Hrow with "Hw") as "H".
      iApply (run_wand (read k) with "H"). iIntros (out) "[%Hread $]".
      by apply (read_exact cfg reserve) in Hread as [-> _]. }
    iMod (realize_direct (λ _, Fetch) id (read k) rs k (realize_fetch cfg reserve γ η δ ζ k)
      (x,i) _ with "H") as (out) "(-> & $ & $)".
    iModIntro. iPureIntro. by apply (fetch_at cfg reserve m base _ _ _ _ _ _ Hview Hsize).
  Qed.

  Variable drop : binding Σ Id unit.
  Variable R : gmultiset Id -> Id -> state -> state -> Prop.
  Local Notation write := (GraphSlot.change cfg reserve γ η δ ζ drop).
  Local Notation select := (λ a : Id * option Id, writing_slot a.2).
  Local Notation updated := (GraphSlot.installed).

  Lemma change rs w x h xs i v :
    view cfg w x = Some (ListPayload,h,xs) -> (Z.of_nat (length xs) <= m)%Z ->
    realizable drop ->
    let j := tuple_index xs i in
    drops cfg γ η δ ζ R drop -∗ accepted_ref hold v -∗ store w rs None ==∗
    ∃ out after, ⌜sequence_write model v x w i out after /\
      match at_index xs j with
      | Some old => out = Returned tt /\ R rs old (updated w x h xs j v) after
      | None => out = Raised (index_id reserve) /\ after = w
      end⌝ ∗ accepted_ref hold v ∗ store after rs (pending out).
  Proof.
    iIntros (Hview Hsize Hdrop j) "#Hd Hv Hw".
    have Hrow := proj1 (proj1 (exposed cfg _ _ _ _ _) Hview).
    have Hslot : supports_slot ListPayload (writing_slot v) = true by done.
    iPoseProof (run_direct select fst write rs ListPayload w (x,v) h xs i _ Hview Hslot Hsize
      with "Hw [Hv]") as "H".
    { iIntros "Hw". iApply (run_change cfg reserve γ η δ ζ drop R w rs x h xs j v Hrow
        with "Hd Hv Hw"). }
    iMod (realize_direct select fst write rs ListPayload
      (realize_change cfg reserve γ η δ ζ drop Hdrop) (x,v,i) _ with "H")
      as (out after [Hstep HR]) "[Hv Hw]".
    iModIntro. iExists out,after. iFrame. iPureIntro. split.
    - by apply (write_at cfg reserve m base _ _ _ _ _ _ _ _ Hview Hsize).
    - rewrite /update in Hstep. destruct (at_index xs j); tauto.
  Qed.
End Builtin.
