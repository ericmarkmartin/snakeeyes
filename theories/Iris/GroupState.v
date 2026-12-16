From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Indexed Construction SequenceStorage
  BuilderProfile BuildValue.
From SnakeEyes.Iris Require Import Ownership RootList ArgumentList SequenceStorage
  BuilderState PackState GraphIndicator GraphRoots CountedGraph GraphArguments BuildParse.

Section Accounting.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : builder_profile Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Variable empty none system typ : Id.
  Local Notation state := (shared policy γ η ρ empty none system typ).
  Local Notation reader := (counted γ ρ system typ).
  Local Notation frame := (suspended policy γ η empty none).
  Local Notation store := (sequence_store γ η).
  Local Notation hold := (root γ).
  Local Notation roots := (list_roots γ).
  Local Notation heap := sequence_heap.
  Implicit Types (w : sequence_world Id) (rs : gmultiset Id) (args : list (ownership * Id)).

  (* Keep the exact multiplicity of all roots except the indicator.
     A temporary may be retired only when its identity is absent from
     both the base multiset and the current indicator. *)
  Definition precise w rs err := (reader (heap w) rs err ∗ frame w)%I.
  Definition permanent :=
    (builder_cache policy γ ∗ cache policy γ η empty ∗
     hold none ∗ hold system ∗ hold typ)%I.

  Lemma storage w rs err :
    precise w rs err ⊣⊢
      store w (with_indicator rs err) ∗ error_slot γ ρ err ∗ permanent.
  Proof.
    iSplit.
    - iIntros "[[Hs [He [Hsys Htyp]]] [(%Hc & Hmap & Hbuilder) [Hcache Hnone]]]".
      iSplitL "Hs Hmap"; [by iFrame|by iFrame].
    - iIntros "[(%Hc & Hs & Hmap) [He (Hbuilder & Hcache & Hnone & Hsys & Htyp)]]".
      iSplitL "Hs He Hsys Htyp"; [by iFrame|by iFrame].
  Qed.

  Lemma reveal w :
    state w None -∗ ∃ rs, precise w rs None.
  Proof.
    rewrite parser_view. iIntros "[Hw Hframe]".
    iDestruct (open_count with "Hw") as (rs) "Hw". iExists rs. by iFrame.
  Qed.

  Lemma hide w rs err :
    precise w rs err -∗ state w err.
  Proof.
    rewrite parser_view. iIntros "[Hw $]". by iApply (hide_count with "Hw").
  Qed.

  Lemma facts w rs :
    precise w rs None -∗
    ⌜consistent w ∧ heap_closed (heap w) ∧ (∀ x, x ∈ rs -> live (heap w) x) ∧
      is_class (heap w) (payload_class policy TuplePayload) ∧
      live (heap w) typ ∧ live (heap w) (build_fault policy AllocationFailed)⌝.
  Proof.
    rewrite storage.
    iIntros "(Hs & _ & (_ & Hclass & Herrors) & _ & _ & _ & Htyp)".
    iDestruct (class_ticket_valid with "Hs Hclass") as %Hclass.
    iDestruct (big_sepL_elem_of _ (reserve_ids policy) (build_fault policy AllocationFailed)
      with "Herrors") as "Herr"; first by right; left.
    iDestruct (sequence_root_live with "Hs Htyp") as %Htyp.
    iDestruct (sequence_root_live with "Hs Herr") as %Herr.
    iDestruct "Hs" as "(%Hc & (%Hclosed & %Hroots & _) & _)".
    done.
  Qed.

  Lemma arguments_live w rs args loans :
    covers loans (inputs Retain args) ->
    precise w rs None -∗ roots loans -∗ roots (inputs Transfer args) -∗
    ⌜items_live w args.*2 ∧ list_to_set_disj (inputs Transfer args) ⊆ rs⌝.
  Proof.
    rewrite storage. iIntros (Hcover) "[(_ & Hs & _) _] Hl Hm".
    iDestruct (list_roots_live with "Hs Hl") as %Hl.
    iDestruct (list_roots_live with "Hs Hm") as %Hm.
    iDestruct (list_roots_included with "Hs Hm") as %Hsub.
    iPureIntro. split; last done. intros x Hx.
    destruct (inputs_complete args x Hx) as [Hr|Hr].
    - exact (proj1 (Forall_forall _ _) Hl x (Hcover x Hr)).
    - exact (proj1 (Forall_forall _ _) Hm x Hr).
  Qed.
End Accounting.
