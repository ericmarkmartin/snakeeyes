From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Indexed SequenceStorage GraphTuple
  GraphCollection GraphCollectionAPI GraphIndex GraphList GraphListEdit GraphSlot GraphSigned
  ListFinalizer.
From SnakeEyes.Iris Require Import Contract Ownership Methods OperatorPhase CountedGraph
  GraphList GraphListRelease ListFinalizer GraphReentry SignedBuiltin.

Section Release.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable profile : edit_profile cfg.
  Variable m : Z.
  Variable base : sequence_model (queue_state Id) Id Id m.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Variable watched target : Id.
  Hypothesis permits : forall x g after,
    allowed watched target x g after -> on_item_release (operations cfg) x g after.
  Local Notation state := (queue_state Id).
  Local Notation hold := (root γ).
  Local Notation store := (managed cfg γ η δ ζ).
  Local Notation reserve := (missing profile).
  Local Notation model := (GraphSigned.model cfg reserve m base).
  Local Notation drop := (finalizer cfg γ η δ ζ profile watched target).
  Local Notation effect := (ListFinalizer.result watched target cfg profile).
  Local Notation relation := (chose cfg profile watched target).
  Implicit Types (w : state) (rs : gmultiset Id) (x old : Id)
    (h : sequence_header Id) (xs : list Id) (i : Z) (v : option Id).

  Definition reply w rs x h xs i v :=
    let j := tuple_index xs i in
    match at_index xs j with
    | Some old => (Returned tt, effect (edit w x h (changed xs j v)) rs old)
    | None => (Raised (index_id reserve), w)
    end.

  (* Cleanup is run with the graph left by the change. Neither a
     rejected assignment nor a rejected deletion triggers a drop. *)
  Lemma change w rs x h xs i v :
    view cfg w x = Some (ListPayload,h,xs) -> (Z.of_nat (length xs) <= m)%Z ->
    let r := reply w rs x h xs i v in
    accepted_ref hold v -∗ store w rs None ==∗
    accepted_ref hold v ∗ store r.2 rs (pending r.1) ∗
      ⌜sequence_write model v x w i r.1 r.2⌝.
  Proof.
    iIntros (Hview Hsize r) "Hv Hw".
    iMod (SignedBuiltin.change cfg reserve m base γ η δ ζ drop relation rs w x h xs i v
      Hview Hsize (realize_finalizer cfg γ η δ ζ profile watched target)
      with "[] Hv Hw") as (out after [Hstep Hafter]) "[$ Hw]".
    { iApply (finalizer_contract cfg γ η δ ζ profile watched target permits). }
    rewrite /r /reply. rewrite /Iris.GraphSlot.installed /chose in Hafter.
    destruct (at_index xs (tuple_index xs i)) as [old|]; destruct Hafter as [-> ->]; by iFrame.
  Qed.

  (* A preceding successful PySequence_GetItem supplies a root to the
     same object. The finalizer cannot run inside the following
     write, even when it removes the last list edge to that item. *)
  Lemma keep w rs x h xs i v old :
    view cfg w x = Some (ListPayload,h,xs) -> (Z.of_nat (length xs) <= m)%Z ->
    at_index xs (tuple_index xs i) = Some old ->
    let next := edit w x h (changed xs (tuple_index xs i) v) in
    accepted_ref hold v -∗ store w rs None ==∗
    accepted_ref hold v ∗ hold old ∗ store next (rs ⊎ {[+ old +]}) None ∗
      ⌜sequence_read model x w i (Returned old) w /\
        sequence_write model v x w i (Returned tt) next⌝.
  Proof.
    iIntros (Hview Hsize Hi next) "Hv Hw".
    iMod (SignedBuiltin.get cfg reserve m base γ η δ ζ rs ListPayload w x h xs i Hview Hsize
      with "Hw") as "(Hw & Hr & %Hread)".
    rewrite Hi in Hread. iEval (rewrite Hi) in "Hw". iEval (rewrite Hi) in "Hr".
    have Hkept : old ∈ rs ⊎ {[+ old +]} by multiset_solver.
    have Heffect := protected cfg profile watched target permits
      (edit w x h (changed xs (tuple_index xs i) v)) _ old Hkept.
    iMod (change w (rs ⊎ {[+ old +]}) x h xs i v Hview Hsize with "Hv Hw")
      as "[$ Hw]".
    iEval (rewrite /reply Hi Heffect) in "Hw".
    iDestruct "Hw" as "[Hw %Hwrite]". iModIntro. iFrame "Hr Hw". by iPureIntro.
  Qed.
End Release.
