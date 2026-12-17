From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram.
From SnakeEyes.Iris Require Import Methods Ownership CountedTransition.
Require SnakeEyes.Iris.RegisteredDrop.

Section Result.
  Context `{Countable Id} {S : Type}.
  Local Notation result := (api_result Id Id).

  (* A successful owned result can be closed immediately or handed to
     the client. A pending exception occupies its own root throughout. *)
  Definition close_with (release : Id -> option Id -> S -> S) (out : result) (s : S) :=
    match out with Returned x => release x None s | Raised _ => s end.

  Variable p : program S Id.
  Definition close (out : result) (s : S) := close_with (dispose p) out s.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable pool : object_heap Id.
  Variable η : gname.
  Local Notation state := (counted γ pool η).

  Definition returned rs (out : result) s :=
    (success_refs (root γ) out ∗ state s (register rs (issued Some out)) (pending out))%I.

  (* Releasing a result requires only its own callback. The callback
     may change the world, including by invoking other operations. *)
  Lemma release_with release rs out next :
    returned rs out next ==∗ state (close_with release out next) rs (pending out).
  Proof.
    iIntros "[Hout Hw]". destruct out as [x|e]; last by iFrame.
    set saved := (next,rs ⊎ {[+ x +]}).
    iPoseProof (RegisteredDrop.implement γ pool η Some release $! x None saved
      with "Hout Hw") as "H".
    iMod (RegisteredDrop.realize γ pool η Some release x _ with "H") as (u) "H".
    iDestruct "H" as (last Hstep) "Hw".
    change (last = RegisteredDrop.counted Some release x None saved) in Hstep. subst last.
    have Heq : RegisteredDrop.counted Some release x None saved =
        (close_with release (Returned x) next,rs).
    { unfold RegisteredDrop.counted,saved,close_with. simpl. f_equal. multiset_solver. }
    iEval (rewrite Heq) in "Hw". by iFrame.
  Qed.

  Lemma release_root rs out next :
    returned rs out next ==∗ state (close out next) rs (pending out).
  Proof. exact (release_with (dispose p) rs out next). Qed.
End Result.
