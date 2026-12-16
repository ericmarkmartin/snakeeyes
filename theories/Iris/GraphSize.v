From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Length ContainerSize Indexed
  SequenceStorage GraphTuple HintExample GraphCollection GraphCollectionAPI GraphIndex
  GraphSlot GraphSigned GraphSize.
From SnakeEyes.Iris Require Import Contract Effects Ownership Publication StorageRead
  GraphList GraphMeasure Realization RealizeEffects IndexDispatch Size ContainerSize StoredDispatch.

Section Size.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable m : Z.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation active := (GraphList.runtime cfg γ η δ ζ).
  Local Notation hold := (root γ).
  Local Notation handle := (logical_handle hold).
  Local Notation count := (length_value m).
  Local Notation entry := (binding Σ Id (api_result count Id)).
  Local Notation fields := (sizes cfg m).
  Implicit Types (k : array_kind) (w : state) (x : Id) (protocol : length_protocol).

  (* The direct getters read the payload visible at the instant of
     the call. Even a subclass with a length override can use them. *)
  Definition payload k := storage_read active (fields (container k)).

  Lemma realize_payload k : realizable (payload k).
  Proof. exact (realize_storage_read active (fields (container k))). Qed.

  Lemma payload_contract k :
    ⊢ container_size_spec fields active handle (container k) (payload k).
  Proof.
    iIntros "!>" (p x w n Hn) "[-> Hx] Hw".
    iExists w,None,n. iFrame "Hw". iSplit; first done. iIntros "Hw". by iFrame.
  Qed.

  Variable sq : sequence_model state Id Id m.
  Variable has_mapping : state -> Id -> bool.
  Variable mapping_count : Id -> effect state count Id.
  Variable run_sequence run_mapping : entry.
  Local Notation lookup := (GraphSize.lookup cfg m sq has_mapping).
  Local Notation missing := (unavailable cfg).
  Local Notation invoke := (GraphSize.invoke cfg m sq mapping_count).
  Local Notation action := (GraphSize.size cfg m sq has_mapping mapping_count).
  Local Notation measure k := (GraphMeasure.measure cfg γ η δ ζ m k).
  Local Notation fail := (refuse cfg γ δ TypeFault).

  Definition service (enabled : state -> Id -> bool) (method : Id -> effect state count Id)
      (call : entry) : iProp Σ :=
    (□ ∀ x w, ⌜enabled w x = true⌝ -∗ hold x -∗ active w None -∗
      run_effect active call x (method x) w (λ _ _, hold x))%I.

  Definition sequence_spec := adjust_length_spec sq active hold id run_sequence.
  Definition mapping_spec := service has_mapping mapping_count run_mapping.

  Definition handlers slot : entry :=
    match slot with
    | Payload k => measure k
    | SequenceMethod => run_sequence
    | MappingMethod => run_mapping
    end.

  Definition read protocol := StoredDispatch.dispatch active (lookup protocol) handlers fail.

  Lemma realize_read protocol :
    realizable run_sequence -> realizable run_mapping -> realizable (read protocol).
  Proof.
    intros Hsq Hmp. refine (StoredDispatch.realize_dispatch active (lookup protocol) handlers
      fail _ (realize_refuse cfg γ δ TypeFault)).
    intros [k| |]; [exact (realize_measure cfg γ η δ ζ m k)|exact Hsq|exact Hmp].
  Qed.

  Local Notation selected p s :=
    (selected_spec active handle (lookup p) (Some s) (invoke s) (handlers s)).

  Lemma selected_service protocol slot enabled :
    (forall w x, lookup protocol w x = Some slot -> enabled w x = true) ->
    service enabled (invoke slot) (handlers slot) -∗ selected protocol slot.
  Proof.
    iIntros (Henabled) "#Hservice". iIntros "!>" (p x w Hroute) "[-> Hx] Hw".
    have Hrun := Henabled w x Hroute.
    iPoseProof ("Hservice" $! x w with "[//] Hx Hw") as "H".
    iApply (run_wand (handlers slot) with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[Hx Hw]". iExists after. by iFrame.
  Qed.

  Lemma selected_payload protocol k : ⊢ selected protocol (Payload k).
  Proof.
    iIntros "!>" (p x w Hroute) "[-> Hx] Hw".
    destruct (known_payload cfg m sq has_mapping protocol w x k Hroute) as [xs Hrow].
    iDestruct "Hw" as (rs) "Hw".
    iPoseProof (run_measure cfg γ η δ ζ m k w rs x xs Hrow with "Hw") as "H".
    iApply (run_wand (measure k) with "H"). iIntros (out) "[-> Hw]".
    iExists w. iSplit; first by iPureIntro; exists xs.
    iSplitL "Hx"; first by iFrame. by iExists rs.
  Qed.

  Lemma selected_missing protocol :
    ⊢ selected_spec (R:=count) active handle (lookup protocol) None
      (missing_action (missing protocol)) fail.
  Proof.
    iIntros "!>" (p x w _) "[-> Hx] Hw". iDestruct "Hw" as (rs) "Hw".
    iPoseProof (run_refuse cfg γ η δ ζ (A:=count) w rs x TypeFault with "Hw") as "H".
    iApply (run_wand fail with "H"). iIntros (out) "[-> Hw]".
    iExists w. iSplit; first by iPureIntro; exists (report cfg TypeFault).
    iSplitL "Hx"; first by iFrame. by iExists rs.
  Qed.

  Lemma selected_handlers protocol :
    sequence_spec -∗ mapping_spec -∗ □ ∀ slot, selected protocol slot.
  Proof.
    iIntros "#Hsq #Hmp".
    iIntros "!>" ([k| |]).
    + iApply selected_payload.
    + by iApply (selected_service protocol SequenceMethod (has_seq_length sq)
        (sequence_selected cfg m sq has_mapping protocol) with "Hsq").
    + by iApply (selected_service protocol MappingMethod has_mapping
        (mapping_selected cfg m sq has_mapping protocol) with "Hmp").
  Qed.

  (* The same sequence handler can discharge both this API and the
     length-adjustment obligation in the signed item API. *)
  Lemma size_contract protocol :
    sequence_spec -∗ mapping_spec -∗
    generic_size_spec m (lookup protocol) (missing protocol) invoke active handle (read protocol).
  Proof.
    iIntros "Hsq Hmp".
    iApply (implement_size m (lookup protocol) (missing protocol) invoke active handle
      (read protocol) handlers fail with "[] [Hsq Hmp] []").
    - iApply StoredDispatch.forwards.
    - by iApply (selected_handlers with "Hsq Hmp").
    - iApply selected_missing.
  Qed.

  Lemma execute protocol x w answer next :
    realizable run_sequence -> realizable run_mapping ->
    effect_at (action protocol x) w answer next ->
    sequence_spec -∗ mapping_spec -∗ hold x -∗ active w None ==∗
      hold x ∗ active next (pending answer).
  Proof.
    iIntros (Hsq Hmp Hstep) "Hs Hm Hx Hw".
    iPoseProof (size_contract protocol with "Hs Hm") as "#Hapi".
    iPoseProof ("Hapi" $! x x w with "[Hx] Hw") as "H"; first by iFrame.
    iMod (realize_read protocol Hsq Hmp x _ with "H") as (out after Hrun) "[[_ Hx] Hw]".
    destruct (proj1 (Hstep out after) Hrun) as [-> ->]. by iFrame.
  Qed.

  Lemma index_contract (reserve : index_reserve cfg) :
    sequence_spec -∗ mapping_spec -∗
    adjust_length_spec (GraphSigned.model cfg reserve m sq) active hold id (read SequenceSize).
  Proof.
    iIntros "Hs Hm".
    iPoseProof (size_contract SequenceSize with "Hs Hm") as "#Hapi".
    iIntros "!>" (x w Hlen) "Hx Hw".
    iPoseProof ("Hapi" $! x x w with "[Hx] Hw") as "H"; first by iFrame.
    iApply (run_wand (read SequenceSize) with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hrun) "[[_ Hx] Hw]".
    iExists after. iFrame "Hx Hw".
    iPureIntro. by apply (signed_size cfg m sq has_mapping mapping_count reserve _ _ _ _ Hlen).
  Qed.

  (* Execute the same two calls used by the C wrapper. Only a
     successful dynamic call opens the post-callback payload. *)
  Lemma then_payload protocol k x w :
    realizable run_sequence -> realizable run_mapping ->
    readable_after fields (container k) (action protocol) x w ->
    sequence_spec -∗ mapping_spec -∗ hold x -∗ active w None ==∗
      ∃ out after, ⌜size_then_payload fields (container k) (action protocol) x w out after⌝ ∗
        hold x ∗ active after (pending out).
  Proof.
    iIntros (Hsq Hmp Hvalid) "Hs Hm Hx Hw".
    iPoseProof (size_contract protocol with "Hs Hm") as "#Hapi".
    iPoseProof (payload_contract k) as "#Hdirect".
    iPoseProof (run_size_then_payload fields active handle (action protocol) (container k)
      (read protocol) (payload k) x x w Hvalid with "Hapi Hdirect [Hx] Hw") as "H".
    { by iFrame. }
    iMod (realize_read protocol Hsq Hmp x _ with "H") as ([n|e]) "H".
    - iMod (realize_payload k x _ with "H") as (actual after Hstep) "[[_ Hx] Hw]".
      iModIntro. iExists (Returned actual),after. by iFrame.
    - iDestruct "H" as (after Hstep) "[[_ Hx] Hw]".
      iModIntro. iExists (Raised e),after. by iFrame.
  Qed.
End Size.
