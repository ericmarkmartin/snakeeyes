From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing CacheProgram ContextEdge.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase Collection
  CountedGraph CountedTransition RegisteredReply RegisteredRoots ContextEdge Realization.

Section State.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable get : W -> option Id.
  Local Notation src := (owner site).
  Local Notation pool := (heap site).
  Local Notation held := (accepted_ref (root γ)).

  Definition storage w rs err :=
    (registered γ (pool (get w)) η (w,rs) err ∗
     object_fact γ src 1 (record site (get w)))%I.

  Lemma unpack w rs err :
    storage w rs err ⊣⊢
      state γ site (get w) (with_indicator rs err) ∗ ghost_var η 1 (w,err) ∗ held err.
  Proof.
    iSplit; iIntros "H".
    - iDestruct "H" as "[(Hs & Hv & He) Hd]". by iFrame.
    - iDestruct "H" as "([Hs Hd] & Hv & He)". by iFrame.
  Qed.

  Lemma focus w rs err :
    registered γ (pool (get w)) η (w,rs) err ∗ group_facts γ (records (pool (get w))) ⊣⊢
    storage w rs err ∗ remainder γ site.
  Proof. by rewrite /storage ContextEdge.focus assoc. Qed.

  Lemma read w rs err :
    storage w rs err ==∗ storage w (register rs (get w)) err ∗ held (get w).
  Proof.
    rewrite !unpack register_indicator. iIntros "(Hs & Hv & He)".
    iMod (ContextEdge.read with "Hs") as "[Hs $]". by iFrame.
  Qed.

  (* At the point of publication, the incoming root moves into the
     field and any previous field becomes an ordinary root. The caller
     must perform the subsequent release with this updated world. *)
  Lemma exchange w t rs err new :
    get t = new -> storage w (register rs new) err -∗ held new ==∗
    storage t (register rs (get w)) err ∗ held (get w).
  Proof.
    intros <-. rewrite !unpack !register_indicator. iIntros "(Hs & Hv & He) Hx".
    iMod (ContextEdge.exchange with "Hs Hx") as "[Hs $]".
    iMod (ghost_var_update (t,err) with "Hv") as "Hv". by iFrame.
  Qed.

  Definition getter : binding Σ Id (option Id).
  Proof.
    refine {| run := λ p Φ,(∃ w rs err,⌜p = src⌝ ∗ storage w rs err ∗
      (storage w (register rs (get w)) err -∗ held (get w) -∗ Φ (get w)))%I |}.
    iIntros (p Φ Ψ) "H Hk". iDestruct "H" as (w rs err) "(%Hp & Hw & H)".
    iExists w,rs,err. iFrame. iSplit; first done.
    iIntros "Hw Hx". by iApply ("Hk" with "(H Hw Hx)").
  Defined.

  Lemma run_getter w rs err :
    storage w rs err -∗ run getter src (λ v,⌜v = get w⌝ ∗ held v ∗
      storage w (register rs v) err)%I.
  Proof.
    iIntros "Hw". iExists w,rs,err. iFrame. iSplit; first done.
    iIntros "Hw Hx". by iFrame.
  Qed.

  Lemma realize_getter : realizable getter.
  Proof.
    iIntros (p Φ) "H". iDestruct "H" as (w rs err) "(_ & Hw & H)".
    iMod (read with "Hw") as "[Hw Hx]". iModIntro. iExists (get w).
    by iApply ("H" with "Hw Hx").
  Qed.

  Variable write : W -> option Id -> W.

  Definition swap : binding Σ (Id * option Id) (option Id).
  Proof.
    refine {| run := λ a Φ,(∃ w rs err,let t := write w a.2 in
      ⌜a.1 = src ∧ get t = a.2⌝ ∗ storage w (register rs a.2) err ∗ held a.2 ∗
      (storage t (register rs (get w)) err -∗ held (get w) -∗ Φ (get w)))%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (w rs err) "(%Ha & Hw & Hx & H)".
    iExists w,rs,err. iFrame. iSplit; first done.
    iIntros "Hw Hy". by iApply ("Hk" with "(H Hw Hy)").
  Defined.

  Lemma run_swap w rs err new :
    get (write w new) = new ->
    storage w (register rs new) err -∗ held new -∗
    run swap (src,new) (λ v,⌜v = get w⌝ ∗ held v ∗
      storage (write w new) (register rs v) err)%I.
  Proof.
    iIntros (Hnew) "Hw Hx". iExists w,rs,err. iFrame. iSplit; first done.
    iIntros "Hw Hy". by iFrame.
  Qed.

  Lemma realize_swap : realizable swap.
  Proof.
    iIntros (a Φ) "H". iDestruct "H" as (w rs err) "(%Ha & Hw & Hx & H)".
    iMod (exchange w (write w a.2) rs err a.2 (proj2 Ha) with "Hw Hx") as "[Hw Hy]".
    iModIntro. iExists (get w). by iApply ("H" with "Hw Hy").
  Qed.
End State.
