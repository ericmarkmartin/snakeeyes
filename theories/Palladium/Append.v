From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length Mutation BuilderProfile.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
Require SnakeEyes.Iris.Mutation.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length
  Callbacks SharedLength.

(* The array profile commits to the object graph, preserving the
   effective slots. Resize failures have a separate, unchanged world. *)
Section Model.
  Context `{Countable Id}.
  Variable fault : Id.
  Local Notation world := (sequence_state Id).
  Implicit Types (x : Id) (w : world) (header : sequence_header Id) (items : list Id).

  Definition append_arrays : array_model world Id Id :=
    {| contents := λ family w x, storage_contents family (storage w) x;
       commit_list := λ x items w after,
         commit_items x items (storage w) (storage after) ∧ slots after = slots w;
       index_failure := λ _ w e after, e = fault ∧ after = w;
       release_item := λ _ w after, after = w |}.

  Lemma list_readable x w header items :
    payloads (storage w) !! x = Some (header,Published ListPayload items) ->
    contents append_arrays ListPayload w x = Some items.
  Proof. intros Hrow. simpl. rewrite /storage_contents Hrow /=. apply initialized_full. Qed.

  Lemma append_transition x w header items out after :
    payloads (storage w) !! x = Some (header,Published ListPayload items) ->
    append_call append_arrays x items w x out after ->
    hook_action fault TryAppendSelf x w out after.
  Proof.
    intros Hrow Hcall. unfold append_call in Hcall.
    exists header, items. split; first done.
    inversion Hcall as [final [[[h [ys [Hrow' [_ Hnew]]]] Hslots] _]|e final Herror]; subst.
    - rewrite insert_at_end in Hnew. rewrite Hrow in Hrow'. injection Hrow' as <- <-. left. split; first done.
      destruct after as [st ks]. simpl in Hnew, Hslots. by subst.
    - right. destruct Herror as [-> ->]. done.
  Qed.

  (* On a well-formed heap, the two branches describe exactly the
     outcomes permitted by the public array model, in both directions. *)
  Lemma append_matches x w header items out after :
    heap_closed (objects w) -> consistent (storage w) ->
    payloads (storage w) !! x = Some (header,Published ListPayload items) ->
    (append_call append_arrays x items w x out after <->
      hook_action fault TryAppendSelf x w out after).
  Proof.
    intros Hclosed Hvalid Hrow. split; first by eapply append_transition.
    intros (h & ys & Hy & cases). rewrite Hrow in Hy. injection Hy as <- <-.
    destruct cases as [[-> ->]|[-> ->]]; last by apply InsertFailed.
    apply Inserted. rewrite insert_at_end. split.
    - split; last done. exists header, items. split; first done. split; last done.
      intros y Hy. apply elem_of_app in Hy as [Hy|Hy].
      + exact (published_items_live _ _ _ _ _ Hclosed (Hvalid _ _ _ Hrow) y Hy).
      + rewrite elem_of_cons elem_of_nil in Hy. destruct Hy as [->|[]]. exact (ex_intro _ _ (Hvalid _ _ _ Hrow)).
    - eapply list_readable. simpl. by rewrite lookup_insert_eq.
  Qed.
End Model.


Definition contents_after {Id} (x : Id) (items : list Id) (out : api_result unit Id) :=
  match out with Returned _ => items ++ [x] | Raised _ => items end.

Section Shared.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation world := (sequence_state Id).
  Local Notation state := (graph_runtime objects γ id (sequence_extra fault γ η)).
  Local Notation seq := (sequence_type γ η).
  Local Notation result := (api_result unit Id).
  Local Notation arrays := (append_arrays fault).
  Implicit Types (x : Id) (w : world) (header : sequence_header Id) (items : list Id).

  (* Lend the entire mutable permission during append. Neither a
     handle nor an alias to it contains another copy of that permission. *)
  Definition with_list (runtime : world -> option Id -> iProp Σ) x w err :=
    (runtime w err ∗ ∃ header items,
      ⌜payloads (storage w) !! x = Some (header,Published ListPayload items)⌝ ∗
      published γ η x 1 header ListPayload items)%I.

  Lemma run_self_append {Handle} (runtime : world -> option Id -> iProp Σ)
      (receiver : Handle -> Id -> iProp Σ) entry p x w header items known :
    (∀ before, runtime before None -∗ state before None) ->
    Iris.Mutation.append_spec (with_list runtime x) receiver arrays entry -∗
    seq header ListPayload items known w x -∗ receiver p x -∗ receiver p x -∗ runtime w None -∗
    run entry (p,p) (λ out, ∃ after, ⌜hook_action fault TryAppendSelf x w out after⌝ ∗
      seq header ListPayload (contents_after x items out) known after x ∗
      receiver p x ∗ receiver p x ∗ runtime after (pending_error out))%I.
  Proof.
    iIntros (Hproject) "#Hapi [Hpub %Hslot] Hp Hq Hw".
    iAssert ⌜payloads (storage w) !! x = Some (header,Published ListPayload items)⌝%I
      as %Hrow.
    { iPoseProof (Hproject w with "Hw") as "Hgraph".
      iDestruct (observe_sequence with "Hgraph Hpub") as %[_ Hrow]. done. }
    iPoseProof ("Hapi" $! p p x x items w with "[] Hp Hq [Hpub Hw]") as "H".
    { iPureIntro. by eapply list_readable. }
    { rewrite /with_list. iFrame "Hw". iExists header, items. by iFrame. }
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hcall) "((Hp & Hq) & Hw & Hnew)".
    iDestruct "Hnew" as (hdr xs Hnew) "Hpub".
    have Hstep := append_transition fault _ _ _ _ _ _ Hrow Hcall.
    iExists after. iFrame "Hp Hq Hw". iSplit; first done.
    destruct Hstep as (h & ys & Hy & cases). rewrite Hrow in Hy. injection Hy as <- <-.
    destruct cases as [[-> ->]|[-> ->]]; simpl in Hnew.
    - rewrite lookup_insert_eq in Hnew. injection Hnew as <- <-. by iFrame.
    - rewrite Hrow in Hnew. injection Hnew as <- <-. by iFrame.
  Qed.
End Shared.


Section Palladium.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation world := (sequence_state Id).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation state := (graph_runtime objects γ id aux).
  Local Notation seq := (sequence_type γ η).
  Local Notation arrays := (append_arrays fault).
  Local Notation result := (api_result unit Id).
  Local Notation call := (transition_binding δ (hook_action fault TryAppendSelf)).
  Implicit Types (x : Id) (w : world) (header : sequence_header Id) (items : list Id).

  (* The callback takes a single rooted local. The two logical
     operands of append are aliases of that local. The domain
     restriction is essential when projecting to the first operand. *)
  Definition self_runtime x w err := (root γ x ∗ physical δ state w err)%I.
  Definition self_handle x (p y : Id) : iProp Σ := ⌜p = x ∧ y = x⌝%I.
  Definition self_entry : binding Σ (Id * Id) result.
  Proof.
    refine {| run := λ pair, run call pair.1 |}. intros pair Φ Ψ. apply run_wand.
  Defined.

  Lemma self_contract x :
    ⊢ Iris.Mutation.append_spec (with_list γ η (self_runtime x) x)
      (self_handle x) arrays self_entry.
  Proof.
    iIntros "!>" (p q a b items w Hitems [-> ->] [-> ->]) "((Hx & Ht & Hw) & Hlist)".
    iDestruct "Hlist" as (header ys Hrow) "Hpub".
    rewrite (list_readable fault _ _ _ _ Hrow) in Hitems. injection Hitems as ->.
    iAssert ⌜heap_closed (objects w) ∧ consistent (storage w)⌝%I as %[Hclosed Hvalid].
    { iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "[(%Hok & Hstore & _) _]".
      iDestruct (store_closed with "Hstore") as %Hclosed. done. }
    iExists w. iFrame "Ht". iSplit.
    { iPureIntro. exists (Raised fault), w, header, items. split; first done. by right. }
    iIntros (out after Hstep) "Ht".
    have Hcall := (proj2 (append_matches fault _ _ _ _ _ _ Hclosed Hvalid Hrow)) Hstep.
    iAssert (|==> with_list γ η (self_runtime x) x after (pending_error out))%I
      with "[Hx Ht Hw Hpub]" as ">Hlist"; last first.
    { iModIntro. iExists after. by iFrame. }
    destruct Hstep as (h & xs & Hx & cases). rewrite Hrow in Hx. injection Hx as <- <-.
    destruct cases as [[-> ->]|[-> ->]].
    - iEval (rewrite state_store) in "Hw". iDestruct "Hw" as (rs) "(Hs & Hfault & _)".
      set profile := BuilderProfile (λ _, sequence_class header) (λ _, limit) (λ _, fault) (λ _, fault).
      iMod (append_list (builder_effects profile) γ η (storage w) rs x header items x
        with "Hs Hpub Hx") as "(Hs & Hpub & Hx & _)".
      iModIntro. rewrite /with_list /self_runtime /physical. iFrame "Ht Hx".
      iSplitL "Hs Hfault".
      + rewrite state_store. iExists rs. by iFrame.
      + iExists header, (items ++ [x]). iFrame. iPureIntro. simpl. by rewrite lookup_insert_eq.
    - iMod (raise_fault with "Hw") as "Hw".
      iModIntro. rewrite /with_list /self_runtime /physical. iFrame "Ht Hx Hw".
      iExists header, items. by iFrame.
  Qed.
  Definition append_reading x header items known :
      postcondition Σ world Id :=
    λ after out, (observed_sequence limit fault γ η x header ListPayload (items ++ [x])
      known after out ∨ (⌜out = Raised fault⌝ ∗ seq header ListPayload items known after x))%I.

  Lemma type_try_append x header items known :
    typed (sequence_model limit fault) γ δ objects aux
      (initial γ η x header ListPayload items known) (alias_then_length TryAppendSelf)
      (append_reading x header items known).
  Proof.
    eapply TyCopy with (x := x); first done.
    eapply TyCall with (x := x) (Δ := aliases γ η x header ListPayload (items ++ [x]) known);
      [done|done| |].
    - iIntros (w) "Hx Hw Henv".
      iEval (rewrite (alias_evidence γ η x header ListPayload items known w)) in "Henv".
      iPoseProof (run_self_append fault γ η (self_runtime x) (self_handle x) self_entry
        x x w header items known with "[] Henv [] [] [Hx Hw]") as "H".
      + by iIntros (before) "(_ & _ & $)".
      + iApply self_contract.
      + done.
      + done.
      + by iFrame.
      + iApply (run_wand call with "H"). iIntros (out) "H".
        iDestruct "H" as (after Hstep) "(Hseq & _ & _ & Hx & Hw)".
        iExists after. iFrame "Hx Hw". destruct out as [[]|e].
        * rewrite /call_post alias_evidence. done.
        * destruct Hstep as (h & ys & _ & [[Heq _]|[[= ->] _]]); first discriminate.
          iRight. by iFrame.
    - eapply type_size_post with (x := x) (header := header) (family := ListPayload)
        (items := items ++ [x]) (known := known); first done.
      + iIntros (w) "Henv". by rewrite alias_evidence.
      + by iIntros (after out) "H"; iLeft.
  Qed.
End Palladium.
