From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Text ParseArgs ParseKeywords ArgumentSlots
  KeywordFlow KeywordRun KeywordEdit KeywordHeap KeywordPin.
From SnakeEyes.Iris Require Import Contract Realization Ownership Reference OptionalObject
  GraphRoots GraphHandles CountedGraph StateStep CursorState KeywordCode KeywordFlow
  KeywordRun KeywordGraph KeywordHeap KeywordClients KeywordAPI KeywordPin.

(* Exact accounting is useful inside an implementation. Hiding the
   count allows the caller to retain additional roots between calls. *)
Section Hiding.
  Context {Σ : gFunctors} {W O E P V I : Type}.
  Variable m : machine W O E.
  Variable state : I -> W -> option E -> iProp Σ.
  Variable cell : P -> V -> iProp Σ.
  Variable encode : W * O -> V.
  Variable occupied : I -> W -> O -> iProp Σ.
  Variable eligible : O -> Prop.

  Lemma hide_updates :
    (forall i, updates m (state i) cell encode (occupied i) eligible) ->
    updates m (λ w err, ∃ i, state i w err)%I cell encode
      (λ w x, ∃ i, occupied i w x)%I eligible.
  Proof.
    intros Hall. rewrite /updates. split; [|split; [|split; [|split]]].
    - iIntros (x w Hx) "H". iDestruct "H" as (i) "H".
      destruct (Hall i) as [Hpin _]. iMod (Hpin _ _ Hx with "H") as "H". by iExists i.
    - iIntros (key w) "H". iDestruct "H" as (i) "H".
      destruct (Hall i) as (_ & Hlookup & _).
      iMod (Hlookup key w with "H") as "H". iModIntro.
      destruct (fetch m key w).1 as [[x|]|e]; by iExists i.
    - iIntros (x w p v) "H Hp". iDestruct "H" as (i) "H".
      destruct (Hall i) as (_ & _ & Hwrite & _).
      iMod (Hwrite x w p v with "H Hp") as "[H $]". by iExists i.
    - iIntros (x w) "H". iDestruct "H" as (i) "H".
      destruct (Hall i) as (_ & _ & _ & Hdrop & _).
      iMod (Hdrop x w with "H") as "H". by iExists i.
    - iIntros (why w) "H". iDestruct "H" as (i) "H".
      destruct (Hall i) as (_ & _ & _ & _ & Hwhy).
      iMod (Hwhy why w with "H") as "H". by iExists i.
  Qed.
End Hiding.

Local Notation address := (option gname).
Local Notation word := (λ saved : scene * nat, Some saved.2).
Local Notation positional := (λ x, x = first).
Local Notation stable := Runtime.KeywordPin.graph.

Section Export.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * phase), !ghost_varG Σ (cursor_cell nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation base := (λ rs, preserving (protected ⊎ rs)).
  Definition runtime w err :=
    (∃ rs, KeywordGraph.runtime γ η (base rs) w err)%I.
  Definition held w x :=
    (∃ rs, KeywordGraph.held γ η (base rs) w x)%I.

  Lemma exported_updates : updates pinned runtime handle word held positional.
  Proof.
    apply (hide_updates pinned (λ rs,KeywordGraph.runtime γ η (base rs))
      handle word (λ rs,KeywordGraph.held γ η (base rs)) positional).
    intros rs. exact (KeywordGraph.services_ready γ η _ _ (preserving_valid γ _) valid_probe).
  Qed.

  Lemma promote :
    ⊢ promote_spec runtime (@eq (option nat)) (graph_handle γ)
      (λ w, live (stable w)) (λ _ x,x) (graph_pin γ).
  Proof.
    iIntros "!>" (v [x|] w err Hborrow) "Hw"; last first.
    { change (v = None) in Hborrow. subst v. by iFrame. }
    destruct Hborrow as [Hlive ->]. iDestruct "Hw" as (rs) "([Hs Hfacts] & Hv & He & _)".
    iApply (run_pin γ (stable w) (with_indicator (protected ⊎ rs) err) x _ Hlive with "Hs").
    iIntros "Hs Hx". iSplitL "Hx"; first by iExists x; iFrame.
    iExists (rs ⊎ {[+ x +]}).
    have Hswap : with_indicator (protected ⊎ rs) err ⊎ {[+ x +]} =
        with_indicator (protected ⊎ (rs ⊎ {[+ x +]})) err.
    { set stable_roots := protected. clearbody stable_roots. destruct err; simpl; multiset_solver. }
    iEval (rewrite Hswap) in "Hs". by iFrame.
  Qed.

  Definition read := header_reader runtime.
  Definition ops := KeywordRun.implementation pinned runtime handle word held positional.
  Definition api := KeywordAPI.implementation read (λ _ _,ops).

  Lemma api_real : realizable api.
  Proof.
    apply realize_implementation.
    - apply realize_step. by iIntros (arg w) "$".
    - intros h k. apply machine_available, exported_updates.
  Qed.

  Theorem api_spec n :
    ⊢ dynamic_spec view (λ _ _,as_operations pinned)
      runtime handle word (reference γ)
      (λ f bytes,⌜f = bytes⌝) (λ ns names,⌜ns = names⌝) (λ _ _,emp) n api.
  Proof. apply graph_spec. Qed.

  Definition completed (fails : bool) p q r (c : option nat) (v : option nat) :=
    (root γ tuple ∗ root γ dictionary ∗ handle p (Some first) ∗ handle q (Some early) ∗
      handle r (if fails then c else Some late) ∗
      owned_result runtime (@eq (option nat)) (graph_handle γ) (result fails) (after fails) v)%I.

  (* The caller may have other pending loans or promoted results. This
     proof uses only the public parser and promotion contracts. *)
  Theorem via_contracts fails p q r (a b c : option nat) bytes :
    matches pattern bytes ->
    root γ tuple -∗ root γ dictionary -∗ runtime (before fails) None -∗
    handle p a -∗ handle q b -∗ handle r c -∗
    run api (Some tuple,Some dictionary,bytes,sparse_names,tt,[p;q;r])
      (λ answer, match answer with
        | Raised _ => completed fails p q r c None
        | Returned _ => run (CursorState.read (@inr Z (option nat))) q
            (λ x,run (graph_pin γ) x (completed fails p q r c))
        end).
  Proof.
    iIntros (Hbytes) "Ht Hd Hw Hp Hq Hr".
    iPoseProof (api_spec 3) as "#Hapi".
    iPoseProof ("Hapi" $! (Some tuple) (Some dictionary) bytes sparse_names tt [p;q;r]
      [a;b;c] pattern bytes sparse_names tuple (Some dictionary) (before fails)
      [first] 2 with "[] [Ht Hd] [Hp Hq Hr] Hw") as "H"; last first.
    - iApply (run_wand with "H"). iIntros (answer) "[([_ Ht] & [_ Hd] & _) H]".
      iDestruct "H" as (out last [Hrun <-]) "[Hw Hp]".
      destruct (KeywordPin.parsed fails _ _ Hrun) as [Hreply ->].
      iEval (rewrite (patch_erased Some _ out) Hreply) in "Hp".
      have Hstatus := f_equal status Hreply. change (status out = status (response (mode fails))) in Hstatus.
      rewrite Hstatus. destruct fails.
      + iDestruct "Hp" as "(Hp & Hq & Hr & _)". by iFrame.
      + iDestruct "Hp" as "(Hp & Hq & Hr & _)".
        iApply (read_at _ q (Some early) _ with "Hq"). iIntros "Hq".
        iPoseProof promote as "#Hpin".
        iPoseProof ("Hpin" $! (Some early) (Some early) (after false) None
          with "[] Hw") as "H".
        { iPureIntro. split; first apply retained. done. }
        iApply (run_wand with "H"). iIntros (v) "[Hroot Hw]". by iFrame.
    - by iFrame.
    - by iFrame.
    - iPureIntro. split; last done. split; first done. split; first apply pattern_names.
      split; first by unfold arity,ParseArgs.positional,pattern; simpl; lia.
      split; first done. split; first done. split; first done.
      split; first apply tuple_source. by destruct fails.
  Qed.
End Export.
