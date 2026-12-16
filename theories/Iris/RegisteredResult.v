From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram.
From SnakeEyes.Iris Require Import Contract Methods Ownership RegisteredReply RegisteredStorage
  CountedTransition Realization.

Section Result.
  Context `{Countable Id} {S : Type}.
  Variable p : program S Id.
  Local Notation result := (api_result Id Id).

  (* A successful owned result can be closed immediately or handed to
     the client. A pending exception occupies its own root throughout. *)
  Definition close (out : result) (s : S) :=
    match out with Returned x => dispose p x None s | Raised _ => s end.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Local Notation state := (counted γ pool η).

  Definition returned rs (out : result) s :=
    (success_refs (root γ) out ∗ state s (register rs (issued Some out)) (pending out))%I.

  Lemma release_root rs out next :
    returned rs out next ==∗ state (close out next) rs (pending out).
  Proof.
    iIntros "[Hout Hw]". destruct out as [x|e]; last by iFrame.
    set saved := (next,rs ⊎ {[+ x +]}).
    iPoseProof (drop_ok p γ pool η $! x None saved with "Hout Hw") as "H".
    have Hdrop : realizable (drop p γ pool η) by apply realize_counted.
    iMod (Hdrop x _ with "H") as (u) "H". iDestruct "H" as (last Hstep) "Hw".
    change (last = released p x None saved) in Hstep. subst last.
    have Heq : released p x None saved = (close (Returned x) next,rs).
    { unfold released,saved,close. simpl. f_equal. multiset_solver. }
    iEval (rewrite Heq) in "Hw". by iFrame.
  Qed.
End Result.
