From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Ternary Reference Construction.
From SnakeEyes.CPython Require Import Increment CountWord SizeDispatch SequenceCheck ReferenceCounts
  ReservePool ListRuntime ListSetRelease TupleSetFrame TupleUnique TupleSet TupleAliases TupleReject.
From SnakeEyes.Examples.Construction Require Import Code Proof.

Local Open Scope Z_scope.

Section Shared.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation model := (storage_construction effects).
  Local Notation owned := (counted_owned γ ptr).

  (* The API's abstract shared flag suffices to select its contract.
     The physical test here uses two distinct caller roots. Neither
     the tuple length nor any slot permission is needed on this path. *)
  Variable t : loc.
  Variable flags : Z.

  Definition shared_receiver p x :=
    (⌜p = ptr x⌝ ∗ root γ x ∗ root γ x ∗
      ⌜feature flags (1 ≪ 26) = true⌝ ∗ object_type p t ∗ type_flags t flags)%I.

  Lemma wp_shared_check e api p iv i q x w (Φ : val -> iProp Σ) :
    val_to_Z iv i64 = Some i ->
    tuple_set_entries e api -∗ shared_receiver p x -∗ runtime w None -∗
    (shared_receiver p x -∗ runtime w None -∗ tuple_refused e true q Φ) -∗
    WP call_three api p iv q {{ Φ }}.
  Proof.
    iIntros (Hi) "Hentries (-> & Ha & Hb & %Hflag & Htype & Hflags) Hw Hnext".
    iDestruct (two_root_words with "Ha Hb Hw") as "(Ha & Hb & %n & %Hn & Hlo & Hhi & Hback)".
    have Hne : n ≠ 1 by rewrite /immortal_threshold in Hn; lia.
    iApply (wp_PyTuple_SetItem e api (ptr x) t flags n [] _ _ _ _ Hi
      with "Hentries [$Htype $Hflags $Hlo $Hhi]").
    rewrite /tuple_attempt Hflag bool_decide_true //.
    iIntros "(Htype & Hflags & Hlo & Hhi)".
    iApply ("Hnext" with "[Ha Hb Htype Hflags] (Hback Hlo Hhi)").
    iSplit; first done. by iFrame.
  Qed.

  Theorem wp_shared_tuple e api :
    (∀ x w, on_item_release effects x w w) ->
    tuple_set_entries e api -∗
    list_release_entries token γ η ptr outside resident reserve effects (ts_xdec e) -∗
    tuple_report effects runtime e true -∗
    shared_tuple_spec model runtime shared_receiver owned api.
  Proof.
    iIntros (Hsame) "#Hentries Hdrop #Hreport".
    iPoseProof (wp_list_release _ _ _ _ _ _ _ _ _ Hsame with "Hdrop") as "#Hrelease".
    iIntros "!>" (p iv q x i y w Hi _) "Hp Hq Hw".
    iApply (wp_shared_check _ _ _ _ _ _ _ _ _ Hi with "Hentries Hp Hw").
    iIntros "Hp Hw". iApply (wp_tuple_refused with "Hrelease Hreport Hq Hw").
    iIntros (err after Hstep) "Hstatus". iFrame "Hp". iExists err, after. by iFrame.
  Qed.

  Theorem wp_client_tuple_shared e client api :
    (∀ x w, on_item_release effects x w w) ->
    fntbl_entry client (impl_client_tuple_fill api) -∗ tuple_set_entries e api -∗
    list_release_entries token γ η ptr outside resident reserve effects (ts_xdec e) -∗
    tuple_report effects runtime e true -∗
    shared_tuple_spec model runtime shared_receiver owned client.
  Proof.
    iIntros (Hsame) "Hclient Hentries Hdrop Hreport".
    iApply (wp_shared with "Hclient").
    by iApply (wp_shared_tuple with "Hentries Hdrop Hreport").
  Qed.
End Shared.
