From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing ParseArgs ArgumentSlots
  KeywordCode KeywordFlow KeywordRun KeywordEdit KeywordHeap KeywordPin.
From SnakeEyes.Iris Require Import Contract Ownership Tracing TracingUpdates MethodGraph
  GraphBootstrap GraphRoots GraphHandles CountedGraph Realization CursorState ArgumentSlots
  KeywordCode KeywordFlow KeywordRun KeywordGraph KeywordHeap.

Local Notation word := (λ saved : scene * nat, Some saved.2).
Local Notation positional := (λ x, x = first).
Local Notation stable := KeywordPin.graph.
Local Notation address := (option gname).

(* Independent protection changes only the root multiset and the
   retirement policy. Use the same graph updates and parser. *)
Section Protected.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * phase), !ghost_varG Σ (cursor_cell nat)}.
  Variable γ : object_names.
  Variable η : gname.

  Definition preserving rs : policy Σ := Policy stable rs (λ _,emp%I).
  Definition keep := preserving protected.
  Local Notation free := (KeywordGraph.runtime γ η keep).
  Local Notation loan := (KeywordGraph.held γ η keep).

  Lemma preserving_valid rs : valid_policy γ (preserving rs).
  Proof.
    split; first apply included. split; first done.
    intros [mode old history] [other current log] [Heq Hchange].
    simpl in Heq. subst other. iIntros "Hs _".
    destruct old,current; try by iFrame.
    - exfalso. discriminate (Hchange eq_refl).
    - iSplitL; last done. iApply (replace_rows γ mode rs with "Hs").
  Qed.

  Lemma valid_keep : valid_policy γ keep.
  Proof. apply preserving_valid. Qed.

  Lemma valid_probe : correct check.
  Proof. intros key w. split; [apply update_change|apply update_available]. Qed.

  Lemma services_ready : updates pinned free handle word loan positional.
  Proof. exact (KeywordGraph.services_ready γ η _ _ valid_keep valid_probe). Qed.

  Definition parse := interpret (implementation pinned free handle word loan positional) task.
  Lemma realize_parse : realizable parse.
  Proof. apply realize_interpret, machine_available, services_ready. Qed.

  Definition client : binding Σ (list address) (option nat).
  Proof.
    refine {| run := λ ps Φ, run parse ps (λ status, match status, ps with
      | Raised _,_ => Φ None
      | Returned _,_::p::_ =>
          run (read (@inr Z (option nat))) p (λ x,run (graph_pin γ) x Φ)
      | _,_ => False%I
      end) |}.
    iIntros (ps Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([u|e]) "H";
      last by iApply "Hk".
    destruct ps as [|p [|q ps]]; try by iDestruct "H" as "[]".
    iApply (run_wand with "H"). iIntros (x) "H". by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_client : realizable client.
  Proof.
    iIntros (ps Φ) "H". iMod (realize_parse ps _ with "H") as ([u|e]) "H"; last by iExists None.
    destruct ps as [|p [|q ps]]; try by iDestruct "H" as "[]".
    iMod (CursorState.realize_read _ q _ with "H") as (x) "H". by iApply realize_pin.
  Qed.

  (* The exceptional path installs one new indicator root. On success
     the promotion acquires a second root of [early]. *)
  Definition outcome fails p q r (c v : option nat) :=
    (⌜v = (encode_result Some None (result fails)).1⌝ ∗
      tracing_state γ (stable (after fails)) (roots fails) ∗
      ghost_var η 1 (after fails,Pending (pending_error (result fails))) ∗
      root γ (if fails then lookup_error else early) ∗
      handle p (Some first) ∗ handle q (Some early) ∗
      handle r (if fails then c else Some late))%I.

  Lemma run_client fails p q r (a b c : option nat) :
    free (before fails) None -∗ handle p a -∗ handle q b -∗ handle r c -∗
    run client [p;q;r] (outcome fails p q r c).
  Proof.
    iIntros "Hw Hp Hq Hr".
    have Hall : admissible positional task by apply compile_inputs; repeat constructor.
    have Hspace : (space task <= length [p;q;r])%nat by apply enough.
    iPoseProof (run_exact pinned free handle word loan positional task (before fails)
      [p;q;r] [a;b;c] Hall Hspace with "Hw [Hp Hq Hr]") as "H"; first by iFrame.
    iApply (run_wand parse with "H"). iIntros (answer) "(-> & Hw & Hp)".
    destruct (parsed fails _ _ (run_execute pinned task (before fails))) as [Houtput _].
    iEval (rewrite (patch_erased Some _ _) Houtput) in "Hp".
    iDestruct "Hw" as "(Hs & Hv & He & _)".
    destruct fails.
    - iDestruct "Hp" as "(Hp & Hq & Hr & _)". by iFrame.
    - iDestruct "Hp" as "(Hp & Hq & Hr & _)".
      iApply (read_at _ q (Some early) _ with "Hq"). iIntros "Hq".
      iDestruct "Hs" as "[Hs Hfacts]".
      iApply (run_pin γ _ protected early _ (retained (after false)) with "Hs").
      iIntros "Hs Hx". by iFrame.
  Qed.
End Protected.

Section Retirement.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * phase), !ghost_varG Σ (cursor_cell nat)}.

  (* The caller supplies and recovers the independent owner. The client
     can be realized from a closed graph with just this extra root. *)
  Lemma protected_call fails :
    ⊢ |==> ∃ γ η p q r v,
      ([∗ mset] x ∈ reserved, root γ x) ∗ root γ early ∗
      outcome γ η fails p q r None v.
  Proof.
    iMod (bootstrap_graph (stable (before fails)) protected (image_closed _ _) (ready _))
      as (γ) "(Hs & _ & Hroots)".
    iEval (rewrite /protected big_sepMS_disj_union big_sepMS_singleton) in "Hroots".
    iMod (ghost_var_alloc (before fails,Pending None)) as (η) "Hv".
    iMod (new_cell (inr (None : option nat))) as (p) "Hp".
    iMod (new_cell (inr (None : option nat))) as (q) "Hq".
    iMod (new_cell (inr (None : option nat))) as (r) "Hr".
    iPoseProof (run_client γ η fails p q r None None None with "[Hs Hv] Hp Hq Hr") as "H";
      first by iFrame.
    iMod (realize_client γ η _ _ with "H") as (v) "H".
    iModIntro. iExists γ,η,p,q,r,v. iDestruct "Hroots" as "[$ $]". done.
  Qed.

  (* The comparison removed the last dictionary edge. The new result
     still owns [early] after the independent owner is released. *)
  Theorem promoted_survives :
    ⊢ |==> ∃ γ η p q r,
      ([∗ mset] x ∈ reserved, root γ x) ∗
      tracing_state γ (stable (after false)) (reserved ⊎ {[+ early +]}) ∗
      ghost_var η 1 (after false,Pending None) ∗ root γ early ∗
      handle p (Some first) ∗ handle q (Some early) ∗ handle r (Some late).
  Proof.
    iMod (protected_call false) as (γ η p q r v)
      "(Hroots & Howner & _ & Hs & Hv & Hreturned & Hp & Hq & Hr)".
    iMod (traced_drop γ _ protected early with "Hs Howner") as "Hs".
    iModIntro. iExists γ,η,p,q,r. by iFrame.
  Qed.

  (* Releasing all remaining owners retires the value on either path.
     An exception root is preserved, and neither output is a root. *)
  Theorem final_release fails :
    let err := pending_error (result fails) in
    ⊢ |==> ∃ γ η p q r,
      ([∗ mset] x ∈ reserved, root γ x) ∗
      tracing_state γ (<[early := None]> (stable (after fails))) (with_indicator reserved err) ∗
      ghost_var η 1 (after fails,Pending err) ∗
      (match err with Some e => root γ e | None => emp end) ∗ retired γ early ∗
      handle p (Some first) ∗ handle q (Some early) ∗
      handle r (if fails then None else Some late).
  Proof.
    intros err. destruct fails.
    - iMod (protected_call true) as (γ η p q r v)
        "(Hroots & Howner & _ & Hs & Hv & Herr & Hp & Hq & Hr)".
      have Hswap : roots true = (reserved ⊎ {[+ lookup_error +]}) ⊎ {[+ early +]}.
      { rewrite /roots /protected /=. multiset_solver. }
      have Hfree : early ∉ (reserved ⊎ {[+ lookup_error +]}).
      { rewrite gmultiset_elem_of_disj_union gmultiset_elem_of_singleton.
        intros [H|H]; [by apply absent_root|discriminate]. }
      iEval (rewrite Hswap) in "Hs".
      iMod (traced_last γ _ _ early plain (attached _ _) Hfree (last_release true)
        with "Hs Howner") as "[Hs Hdead]".
      iModIntro. iExists γ,η,p,q,r. by iFrame.
    - iMod promoted_survives as (γ η p q r) "(Hroots & Hs & Hv & Howner & Hp & Hq & Hr)".
      iMod (traced_last γ _ _ early plain (attached _ _) absent_root (last_release false)
        with "Hs Howner") as "[Hs Hdead]".
      iModIntro. iExists γ,η,p,q,r. by iFrame.
  Qed.
End Retirement.
