From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Length Indexed IndexDispatch
  SequenceStorage GraphTuple HintExample GraphCollection GraphCollectionAPI GraphIndex
  GraphSlot GraphSigned.
From SnakeEyes.Iris Require Import Contract Argument Effects Ownership SequenceStorage
  GraphHandles GraphIndicator GraphRoots CountedGraph GraphReplies GraphCollection GraphList
  StorageRead Loan Realization RealizeEffects Methods ItemCalls IndexDispatch
  RealizeIndex GraphMeasure GraphListRelease GraphSlot.

Section Signed.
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
  Local Notation active := (GraphList.runtime cfg γ η δ ζ).
  Implicit Types (w : state) (x : Id).
  Local Notation model := (GraphSigned.model cfg reserve m base).
  Local Notation kind := (family cfg).
  Local Notation fail := (refuse cfg γ δ TypeFault).
  Local Notation get k := (fetch cfg reserve γ η δ ζ k).
  Local Notation change_one drop := (change cfg reserve γ η δ ζ drop).
  Local Notation pair := (Id * option Id)%type.
  Local Notation write := (λ a : pair, write_item model a.2 a.1).

  Lemma unknown w x :
    kind w x = None -> view cfg w x = None.
  Proof.
    rewrite -(view_kind cfg w x). by destruct (view cfg w x) as [[[k h] xs]|].
  Qed.

  Section Choice.
    Context {X A : Type}.
    Variable loan : X -> iProp Σ.
    Variable owns : A -> iProp Σ.
    Variable obj : X -> Id.
    Local Notation entry := (binding Σ (X * Z) (api_result A Id)).
    Local Notation spec := (item_call_spec active loan no_loan owns).

    Definition tag (a : X) (_ : Z) w := kind w (obj a).
    Definition foreign invoke := selected_item_spec active loan no_loan owns tag invoke None.

    Definition choose (native : array_kind -> entry) (fallback : entry) :=
      select active tag (λ k, match k with Some j => native j | None => fallback end).

    Lemma realize_choose native fallback :
      (forall k, realizable (native k)) -> realizable fallback ->
      realizable (choose native fallback).
    Proof.
      intros Hnative Hfallback. apply (realize_select active tag
        (λ k, match k with Some j => native j | None => fallback end)). by intros [k|].
    Qed.

    Lemma choose_contract (invoke : X -> Z -> effect state A Id) native fallback :
      (□ ∀ k, selected_item_spec active loan no_loan owns tag invoke (Some k) (native k)) -∗
      foreign invoke fallback -∗ spec invoke (choose native fallback).
    Proof.
      iIntros "#Hnative #Hfallback".
      iApply (RealizeIndex.implement active loan no_loan owns tag (λ _, invoke)
        (λ k, match k with Some j => native j | None => fallback end)).
      iIntros "!>" ([k|]); [by iApply "Hnative"|done].
    Qed.

    Variable op : X -> sequence_action.
    Local Notation unsupported src :=
      (λ (a : X) (_ : Z), @reject state A Id (Indexed.missing_action src (op a) (obj a))).
    Definition missing := choose (λ _, fail).
    Definition fallback_fail := foreign (unsupported base).

    Lemma realize_missing fallback :
      realizable fallback -> realizable (missing fallback).
    Proof.
      intros Hfallback. exact (realize_choose (λ _, fail) fallback
        (λ _, realize_refuse cfg γ δ TypeFault) Hfallback).
    Qed.

    Lemma missing_contract invoke fallback :
      fallback_fail fallback -∗
      selected_item_spec active loan no_loan owns
        (λ a, index_path model (op a) (obj a))
        (λ a i, index_body model (op a) (obj a) (invoke a) i MissingIndex)
        MissingIndex (missing fallback).
    Proof.
      iIntros "#Hcustom". iApply (selected_item active loan no_loan owns _ (unsupported model)).
      iApply (choose_contract (unsupported model) (λ _, fail) fallback with "[] []").
      - iIntros "!>" (k). iIntros "!>" (a i w Hkind) "Ha _ Hw".
        iDestruct "Hw" as (rs) "Hw".
        iPoseProof (run_refuse cfg γ η δ ζ (A:=A) w rs (a,i) TypeFault with "Hw") as "H".
        iApply (run_wand fail with "H"). iIntros (out) "[-> Hw]".
        iExists w. iSplit; last by iFrame "Ha"; iSplit; last iExists rs.
        iPureIntro. exists (report cfg TypeFault). split; first done.
        cbn [Indexed.missing_action GraphSigned.model]. by rewrite /tag in Hkind; rewrite Hkind.
      - iIntros "!>" (a i w Hkind) "Ha _ Hw".
        iPoseProof ("Hcustom" $! a i w with "[//] Ha [] Hw") as "H"; first done.
        iApply (run_wand fallback with "H"). iIntros (out) "H".
        iDestruct "H" as (after [e [-> Hstep]]) "H". iExists after. iFrame.
        iPureIntro. exists e. split; first done. cbn [Indexed.missing_action GraphSigned.model].
        by rewrite /tag in Hkind; rewrite Hkind.
    Qed.
  End Choice.

  Definition reads := choose (@id Id) (λ k, get k).
  Definition custom_read := foreign hold hold (@id Id) (read_item base).

  Lemma realize_reads fallback : realizable fallback -> realizable (reads fallback).
  Proof.
    intros Hcustom. exact (realize_choose (@id Id) (λ k, get k) fallback
      (realize_fetch cfg reserve γ η δ ζ) Hcustom).
  Qed.

  Lemma read_contract fallback :
    custom_read fallback -∗
    item_call_spec active hold no_loan hold (read_item model) (reads fallback).
  Proof.
    iIntros "#Hcustom".
    iApply (choose_contract hold hold id (read_item model) (λ k, get k) fallback with "[] []").
    - iIntros "!>" (k). iIntros "!>" (x i w Hkind) "Hx _ Hw".
      destruct (known cfg w x k Hkind) as (h & xs & Hview).
      have Hrow := proj2 (observed cfg w x k h xs Hview).
      iDestruct "Hw" as (rs) "Hw".
      iPoseProof (run_fetch cfg reserve γ η δ ζ k w rs x xs i Hrow with "Hw") as "H".
      iApply (run_wand (get k) with "H"). iIntros (out) "(%Hstep & Hw & Hr)".
      iExists w. iSplit; last first.
      { iSplitL "Hx Hr"; first by iFrame. by iExists _. }
      iPureIntro. cbn [read_item GraphSigned.model]. by rewrite Hview.
    - iIntros "!>" (x i w Hkind) "Hx _ Hw".
      iPoseProof ("Hcustom" $! x i w with "[//] Hx [] Hw") as "H"; first done.
      iApply (run_wand fallback with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "H". iExists after. iFrame.
      iPureIntro. cbn [read_item GraphSigned.model]. by rewrite (unknown w x Hkind).
  Qed.

  Variable drop : binding Σ Id unit.
  Local Notation status := (api_result unit Id).
  Local Notation assignment := (binding Σ (pair * Z) status).

  Definition native_write k : assignment :=
    match k with ListPayload => change_one drop | TuplePayload => fail end.
  Definition writes := choose (@fst Id (option Id)) native_write.
  Definition custom_write := foreign (writing hold) no_loan (@fst Id (option Id))
    (λ a, write_item base a.2 a.1).

  Lemma realize_writes fallback :
    realizable drop -> realizable fallback -> realizable (writes fallback).
  Proof.
    intros Hdrop Hcustom.
    refine (realize_choose fst native_write fallback _ Hcustom).
    intros k. destruct k.
    - exact (realize_change cfg reserve γ η δ ζ drop Hdrop).
    - exact (realize_refuse cfg γ δ TypeFault).
  Qed.

  Variable R : gmultiset Id -> Id -> state -> state -> Prop.

  Lemma write_contract fallback :
    drops cfg γ η δ ζ R drop -∗ custom_write fallback -∗
    item_call_spec active (writing hold) no_loan no_loan write (writes fallback).
  Proof.
    iIntros "#Hdrop #Hcustom".
    iApply (choose_contract (writing hold) no_loan fst write native_write fallback with "[] []").
    - iIntros "!>" (k). iIntros "!>" ([x v] i w Hkind) "[Hx Hv] _ Hw".
      destruct (known cfg w x k Hkind) as (h & xs & Hview).
      iDestruct "Hw" as (rs) "Hw".
      destruct k.
      + have Hrow := proj1 (proj1 (exposed cfg w x ListPayload h xs) Hview).
        iPoseProof (run_change cfg reserve γ η δ ζ drop R w rs x h xs i v Hrow
          with "Hdrop Hv Hw") as "H".
        iApply (run_wand (change_one drop) with "H"). iIntros (out) "H".
        iDestruct "H" as (after [Hstep _]) "[Hv Hw]". iExists after.
        iSplit; first by iPureIntro; cbn [write_item GraphSigned.model fst snd]; rewrite Hview.
        iSplitL "Hx Hv"; last by iExists rs. destruct out; by iFrame.
      + iPoseProof (run_refuse cfg γ η δ ζ (A:=unit) w rs (x,v,i) TypeFault with "Hw") as "H".
        iApply (run_wand fail with "H"). iIntros (out) "[-> Hw]". iExists w.
        iSplit; first by iPureIntro; cbn [write_item GraphSigned.model fst snd]; rewrite Hview.
        iSplitL "Hx Hv"; first by iFrame. by iExists rs.
    - iIntros "!>" ([x v] i w Hkind) "Ha _ Hw".
      iPoseProof ("Hcustom" $! (x,v) i w with "[//] Ha [] Hw") as "H"; first done.
      iApply (run_wand fallback with "H"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "H". iExists after. iFrame.
      iPureIntro. cbn [write_item GraphSigned.model fst snd]. by rewrite (unknown w x Hkind).
  Qed.
End Signed.
