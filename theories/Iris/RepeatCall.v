From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects RepeatCall.
From SnakeEyes.Iris Require Import Contract Effects ObjectCall Reference Temporary ReuseInput.

Section Calls.
  Context {Σ : gFunctors} {W O E A H V : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable keep : iProp Σ.
  Variable valid : W -> Prop.
  Variable action : effect W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable call : binding Σ A V.
  Variable arg : A.

  Definition repeatable : iProp Σ :=
    (□ ∀ w, ⌜valid w⌝ -∗ keep -∗ runtime w None -∗
      run_effect runtime (owned_binding denotes owns call) arg action w (λ _ _, keep))%I.

  Definition post w v := (keep ∗ owned_post runtime denotes owns (twice action release w) v)%I.

  (* Re-establish the entry's precondition in the world left by the
     first invocation. Keep all of the caller's loans for both calls. *)
  Lemma run_twice w drop :
    ready_again action valid w ->
    repeatable -∗ release_spec runtime denotes owns release drop -∗
    owned_test owns test -∗ keep -∗ runtime w None -∗
    run call arg (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ post w z) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗
        run call arg (λ r, ⌜∃ value, denotes r value⌝ ∗ run drop v (λ _, post w r))))%I.
  Proof.
    iIntros ([Hready Hnext]) "#Hcall Hdrop #Htest Hkeep Hw".
    iApply (run_temporary runtime owns owns denotes test release call call drop
      (λ _,arg) arg w keep action (λ _,action) (post w)
      with "(Hcall [//] Hkeep Hw) Hdrop [] [] []").
    - iIntros "!>" (h x) "Ho". iDestruct ("Htest" with "Ho") as "[$ $]". auto.
    - iIntros (h x mid Hstep) "Ho Hkeep Hw".
      iApply (run_effect_frame with "Ho").
      iApply ("Hcall" $! mid with "[] Hkeep Hw"). iPureIntro. exact (Hnext x _ Hstep).
    - iIntros (v) "Hkeep Hout". by iFrame.
  Qed.
End Calls.
