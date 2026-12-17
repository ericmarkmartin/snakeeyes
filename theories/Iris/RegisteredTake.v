From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram ReplyRoots.
From SnakeEyes.Iris Require Import Contract Reference Ownership OperatorPhase GraphTransition
  CountedGraph CountedTransition PrivateReply RegisteredResult RegisteredSweep Realization.

(* PyErr_GetRaisedException changes the owner of exactly one occurrence
   when the indicator is occupied. Its user-facing state is unchanged,
   while the ordinary multiset grows by the transferred reference. *)
Section Take.
  Context {S : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Local Notation held := (accepted_ref (root γ)).
  Local Notation state := (counted γ pool η).
  Local Notation result := (returned γ pool η).
  Local Notation current := (private_roots γ pool η).

  Definition step (_ : unit) (s : S) (err : option Id) := (err,s,@None Id).
  Definition take := counted_step γ pool η step (λ _,None) id.
  Definition reference err v := (⌜v = err⌝ ∗ held err)%I.

  Theorem run_take s rs err :
    state s rs err -∗ run take tt (λ v,reference err v ∗ state s (register rs err) None).
  Proof.
    iIntros "Hw". iDestruct (CountedTransition.pending_live with "Hw") as %Hlive.
    iApply (run_counted γ pool η step (λ _,None) id tt s rs err _
      with "Hw []"); [done|done|done|].
    iIntros "Hw Href". destruct err; by iFrame.
  Qed.

  Lemma implement : ⊢ take_spec current reference take.
  Proof.
    iIntros "!>" (s err) "Hw". iDestruct "Hw" as (rs) "Hw".
    iPoseProof (run_take s rs err with "Hw") as "H".
    iApply (run_wand take with "H"). iIntros (v) "[$ Hw]".
    by iExists (register rs err).
  Qed.

  Theorem realize : realizable take.
  Proof. apply realize_counted. Qed.

  Lemma transfer s rs err :
    state s rs err ==∗ held err ∗ state s (register rs err) None.
  Proof.
    iIntros "Hw". iPoseProof (run_take s rs err with "Hw") as "H".
    iMod (realize _ _ with "H") as (v) "[[_ $] $]". done.
  Qed.

  Theorem capture rs out s :
    result rs out s ==∗ result rs (Returned (reply_id out)) s.
  Proof.
    destruct out as [x|e]; first by iIntros "$".
    iIntros "[_ Hw]". iMod (transfer s rs (Some e) with "Hw") as "[Hx Hw]".
    by iFrame.
  Qed.

  Lemma balance (rs : gmultiset Id) out : at_return rs out = reply_roots rs out.
  Proof.
    rewrite -captured /at_return. by destruct (pending out).
  Qed.
End Take.
