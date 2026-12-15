From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods ObjectCall Publication.

(* One prepared unit may be invoked in a later world, including during
   cleanup. Its proof may contain a linear input, for example one root
   relinquished by N. A successful job supplies one root to its consumer. *)
Record job (Σ : gFunctors) (W O E : Type) := Job {
  action : effect W O E;
  code : program Σ (api_result O E);
  returns : iProp Σ
}.
Arguments Job {Σ W O E} _ _ _.
Arguments action {Σ W O E} _.
Arguments code {Σ W O E} _.
Arguments returns {Σ W O E} _.

Section Job.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation task := (job Σ W O E).

  Definition ready (j : task) :=
    (∀ w, runtime w None -∗ run_effect runtime (code j) tt (action j) w
      (λ out _, returns j ∗ success_refs hold out))%I.

  Definition prepared (jobs : list task) :=
    ([∗ list] j ∈ jobs, ready j)%I.
  Definition returned (jobs : list task) :=
    ([∗ list] j ∈ jobs, returns j)%I.

  Lemma prepared_cons j jobs :
    prepared (j :: jobs) ⊣⊢ ready j ∗ prepared jobs.
  Proof. by rewrite /prepared big_sepL_cons. Qed.
  Lemma returned_cons j jobs :
    returned (j :: jobs) ⊣⊢ returns j ∗ returned jobs.
  Proof. by rewrite /returned big_sepL_cons. Qed.

  Definition transfer (x : O) : task := Job (succeed x) (finish (Returned x)) emp.

  Lemma move x : hold x -∗ ready (transfer x).
  Proof.
    iIntros "Hx" (w) "Hw". iExists w. iFrame. by rewrite /transfer /=.
  Qed.

  Definition loan (x : O) (keep : iProp Σ) (retain : binding Σ O unit) : task :=
    Job (succeed x) (invoke retain x (λ _, finish (Returned x))) keep.

  Lemma borrow x keep retain :
    (∀ w, runtime w None -∗ run retain x (λ _,
      keep ∗ hold x ∗ runtime w None)) -∗ ready (loan x keep retain).
  Proof.
    iIntros "H" (w) "Hw". iApply (run_wand with "(H Hw)").
    iIntros (_) "(Hk & Hx & Hw)". iExists w. by iFrame.
  Qed.

  Definition apply_to {D} (make : binding Σ D (api_result O E)) (d : D)
      (body : effect W O E) (given_back : iProp Σ) : task :=
    Job body (invoke make d finish) given_back.

  Lemma callback {D} (make : binding Σ D (api_result O E)) d body given_back :
    (∀ w, runtime w None -∗ run_effect runtime make d body w
      (λ out _, given_back ∗ success_refs hold out)) -∗
    ready (apply_to make d body given_back).
  Proof. iIntros "H". iExact "H". Qed.

  (* The same job can be the entire format. Publishing transfers the
     result root into the binding's returned handle on success. *)
  Theorem publish {A H} denotes (owns : H -> O -> iProp Σ)
      (to_value : binding Σ (api_result O E) A) j w :
    publication_spec runtime hold denotes owns to_value -∗
    ready j -∗ runtime w None -∗
    run_effect runtime (owned_binding denotes owns (publish_binding (code j) to_value))
      tt (action j) w (λ _ _, returns j).
  Proof.
    iIntros "Hpub Hready Hw".
    iApply (publish_run runtime hold denotes owns (code j) to_value tt (action j)
      w (λ _ _, returns j) with "Hpub"). by iApply "Hready".
  Qed.
End Job.
