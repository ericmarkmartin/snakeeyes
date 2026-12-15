From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects SequenceStorage DictStorage SetStorage.
From SnakeEyes.Iris Require Import Contract Ownership SetStorage Realization.

Section Exchange.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Implicit Types (γ : object_names) (η κ ζ : gname) (w : set_world Id) (rs : gmultiset Id)
    (x key : Id) (header : sequence_header Id) (payload : set_payload Id).
  Local Notation seq w := (sequence_part (mapping w)).
  Local Notation heap w := (sequence_heap (seq w)).
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Implicit Types (items incoming outgoing : list Id).
  Local Notation store := (set_store γ η κ ζ).
  Local Notation fact x := (set_fact γ ζ x 1).

  Fixpoint consume rs items :=
    match items with
    | [] => rs
    | k :: rest => consume (rs ∖ {[+ k +]}) rest
    end.

  Fixpoint issue rs items :=
    match items with
    | [] => rs
    | k :: rest => issue (rs ⊎ {[+ k +]}) rest
    end.

  Definition transfer rs incoming outgoing := issue (consume rs incoming) outgoing.
  Definition roots items := ([∗ list] k ∈ items, root γ k)%I.

  Lemma consume_roots w rs items :
    store w rs -∗ roots items ==∗ store w (consume rs items) ∗
      ⌜items_live (seq w) items⌝.
  Proof.
    revert rs. induction items as [|k items IH]; iIntros (rs) "Hs Hitems".
    - iModIntro. iFrame "Hs". iPureIntro. intros y. by rewrite elem_of_nil.
    - iDestruct "Hitems" as "[Hk Hitems]".
      iDestruct (set_root_live with "Hs Hk") as %Hk.
      iMod (release_root with "Hs Hk") as "Hs".
      iMod (IH with "Hs Hitems") as "[Hs %Hlive]".
      iModIntro. iFrame "Hs". iPureIntro. intros y Hy.
      rewrite elem_of_cons in Hy. destruct Hy as [->|Hy]; auto.
  Qed.

  Lemma issue_roots w rs items :
    items_live (seq w) items -> store w rs ==∗ store w (issue rs items) ∗ roots items.
  Proof.
    revert rs. induction items as [|k items IH]; iIntros (rs Hlive) "Hs".
    - iModIntro. rewrite /roots /=. by iFrame.
    - iMod (acquire_root _ _ _ _ _ _ k with "Hs") as "[Hs Hk]"; first by apply Hlive; left.
      iMod (IH with "Hs") as "[Hs Hitems]"; first by intros y Hy; apply Hlive; right.
      iModIntro. rewrite /roots big_sepL_cons. by iFrame.
  Qed.

  (* Installing an edge consumes a root. Unlinking an edge produces a
     root before releasing it or passing it to the caller. No assumption
     is made about distinctness among the transferred identities. *)
  Lemma exchange w rs x header before incoming payload outgoing :
    balanced before incoming payload outgoing ->
    store w rs -∗ fact x header before -∗ roots incoming ==∗
    store (put_set w x header payload) (transfer rs incoming outgoing) ∗
      fact x header payload ∗ roots outgoing.
  Proof.
    iIntros (Hbalance) "Hs Hx Hin".
    iDestruct (keys_live with "Hs Hx") as %Hold.
    iMod (consume_roots with "Hs Hin") as "[Hs %Hin]".
    have [Hout Hnext] := transfer_preserves _ _ _ _ (live (heap w)) Hbalance Hin Hold.
    iMod (issue_roots _ _ _ Hout with "Hs") as "[Hs Hout]".
    iMod (update_set _ _ _ _ _ _ _ _ _ payload Hnext with "Hs Hx") as "[Hs Hx]".
    iModIntro. by iFrame.
  Qed.

  Context {A B : Type}.
  Variable change : A -> set_payload Id -> option (list Id * set_payload Id * list Id * B).

  Definition edit : binding Σ (Id * A) B.
  Proof.
    refine {| run := λ a Φ, (∃ w rs header old incoming payload outgoing b,
      ⌜change a.2 old = Some (incoming,payload,outgoing,b)⌝ ∗
      ⌜balanced old incoming payload outgoing⌝ ∗
      store w rs ∗ fact a.1 header old ∗ roots incoming ∗
      (store (put_set w a.1 header payload) (transfer rs incoming outgoing) -∗
        fact a.1 header payload -∗ roots outgoing -∗ Φ b))%I |}.
    iIntros (a Φ Ψ) "H Hk".
    iDestruct "H" as (w rs header old incoming payload outgoing b Hchange Hbalance)
      "(Hs & Hx & Hin & H)".
    iExists w,rs,header,old,incoming,payload,outgoing,b. iFrame.
    iSplit; first done. iSplit; first done.
    iIntros "Hs Hx Hout". iApply "Hk". by iApply ("H" with "Hs Hx Hout").
  Defined.

  Lemma realize_edit : realizable edit.
  Proof.
    iIntros (a Φ) "H".
    iDestruct "H" as (w rs header old incoming payload outgoing b Hchange Hbalance)
      "(Hs & Hx & Hin & H)".
    iMod (exchange _ _ _ _ _ _ _ _ Hbalance with "Hs Hx Hin") as "(Hs & Hx & Hout)".
    iModIntro. iExists b. by iApply ("H" with "Hs Hx Hout").
  Qed.

  Lemma run_edit w rs x header old a incoming payload outgoing b Φ :
    change a old = Some (incoming,payload,outgoing,b) ->
    balanced old incoming payload outgoing ->
    store w rs -∗ fact x header old -∗ roots incoming -∗
    (store (put_set w x header payload) (transfer rs incoming outgoing) -∗
      fact x header payload -∗ roots outgoing -∗ Φ b) -∗
    run edit (x,a) Φ.
  Proof.
    iIntros (Hchange Hbalance) "Hs Hx Hin Hk".
    iExists w,rs,header,old,incoming,payload,outgoing,b. by iFrame.
  Qed.
End Exchange.
