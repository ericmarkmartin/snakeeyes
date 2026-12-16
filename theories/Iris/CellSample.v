From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import CleanupTrace.
From SnakeEyes.Iris Require Import Contract StateStep Realization PathCell.

(* A read-only observer has access to the live cells themselves.
   In particular, it can neither infer the pointer from an object
   reference nor acquire an object reference from a pointer. *)
Section Reader.
  Context {W O E : Type} `{!ghost_varG Σ (option O),
    !ghost_varG Σ (list (observation W O E gname))}.
  Local Notation event := (observation W O E gname).
  Local Notation snapshot := (view W O E gname).
  Variable runtime : W -> option E -> iProp Σ.
  Variable ps : list gname.
  Variable log : gname.

  Definition cells vs := ([∗ list] p; v ∈ ps; vs, cell p v)%I.
  Definition observed err (v : snapshot) :=
    (runtime (world v) err ∗ cells (values v) ∗ ghost_var log 1 (history v))%I.
  Definition append (a : gname * O) err (v : snapshot) :=
    View (world v) (values v)
      (history v ++ [Observe a.1 a.2 (world v) err (values v)]).
  Definition watch : binding Σ (gname * O) unit :=
    step (λ _ s, observed s.1 s.2) (λ _ _, tt)
      (λ a s, observed s.1 (append a s.1 s.2)).

  Theorem watch_available : realizable watch.
  Proof.
    apply realize_step. iIntros (a [err v]) "(Hw & Hps & Hlog)".
    iMod (ghost_var_update (history (append a err v)) with "Hlog") as "Hlog".
    by iFrame.
  Qed.

  Lemma run_watch arg err v :
    observed err v -∗ run watch arg (λ _, observed err (append arg err v)).
  Proof. iIntros "H". iExists (err,v). iFrame. by iIntros "$". Qed.

  Lemma run_load p vs i x :
    ps !! i = Some p -> vs !! i = Some (Some x) ->
    cells vs -∗ run load p (λ obj, ⌜obj = x⌝ ∗ cells vs).
  Proof.
    iIntros (Hp Hx) "Hs".
    iDestruct (big_sepL2_lookup_acc _ _ _ i p (Some x) Hp Hx with "Hs") as "[Hp Hs]".
    iExists x. iFrame. iIntros "Hp". iSplit; first done. by iApply "Hs".
  Qed.

  Lemma run_erase p vs i x :
    ps !! i = Some p -> vs !! i = Some (Some x) ->
    cells vs -∗ run erase p (λ _, cells (<[i:=None]> vs)).
  Proof.
    iIntros (Hp Hx) "Hs".
    iDestruct (big_sepL2_insert_acc _ _ _ i p (Some x) Hp Hx with "Hs") as "[Hp Hs]".
    iExists x. iFrame. iIntros "Hp".
    iPoseProof ("Hs" $! p None with "Hp") as "Hs". by rewrite (list_insert_id _ _ _ Hp).
  Qed.
End Reader.
