From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text ParseArgs ArgumentSlots
  KeywordCode KeywordFlow KeywordRun.
From SnakeEyes.Iris Require Import Contract ArgumentSlots Realization StateStep KeywordCode KeywordFlow.

(* A deterministic machine specifies the world changes of each primitive.
   The interpreter still sequences separate acquisitions, stores, releases,
   lookups and reports. Realization is reduced to those five updates. *)
Section Updates.
  Context {Σ : gFunctors} {W O E P V : Type}.
  Variable machine : machine W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable cell : P -> V -> iProp Σ.
  Variable encode : W * O -> V.
  Variable held : W -> O -> iProp Σ.
  Variable eligible : O -> Prop.

  Definition pin_step := step
    (λ x w, (⌜eligible x⌝ ∗ runtime w None)%I)
    (λ x _, x) (λ x w, held w x).

  Definition probe_step := step
    (λ _ w, runtime w None)
    (λ key w, (fetch machine key w).1)
    (λ key w, let reply := fetch machine key w in acquired runtime held reply.2 reply.1).

  Definition write_step := step
    (λ a b, (held b.1 a.2 ∗ cell a.1 b.2)%I)
    (λ _ _,tt) (λ a b, (held (publish machine a.2 b.1) a.2 ∗ cell a.1 (encode (b.1,a.2)))%I).

  Definition release_step := step
    (λ x w, held w x) (λ _ _,tt) (λ x w, runtime (drop machine x w) None).

  Definition signal_step := step
    (λ _ w, runtime w None)
    (λ why w, (abort machine why w).1)
    (λ why w, let reply := abort machine why w in runtime reply.2 (Some reply.1)).

  Definition implementation := Services pin_step probe_step write_step release_step signal_step.

  Lemma implementation_spec :
    ⊢ supports (as_operations machine) runtime cell encode held eligible implementation.
  Proof.
    rewrite /supports. repeat iSplit.
    - iIntros "!>" (x w Hx) "Hw". iExists w. iFrame. iSplit; first done.
      iIntros "H". by iFrame.
    - iIntros "!>" (key w pre seen ps old) "Hw Hb Hps". iExists w. iFrame "Hw".
      iIntros "H". iExists (fetch machine key w).2. by iFrame.
    - iIntros "!>" (x w p v) "Hx Hp". iExists (w,v). iFrame. by iIntros "$".
    - iIntros "!>" (x w pre seen ps old) "Hx Hb Hps". iExists w. iFrame "Hx".
      iIntros "H". iExists (drop machine x w). by iFrame.
    - iIntros "!>" (why w pre seen ps old) "Hw Hb Hps". iExists w. iFrame "Hw".
      iIntros "H". iExists (abort machine why w).2. by iFrame.
  Qed.

  Definition updates :=
    (∀ x w, eligible x -> runtime w None ==∗ held w x) /\
    (∀ key w, runtime w None ==∗
      let reply := fetch machine key w in acquired runtime held reply.2 reply.1) /\
    (∀ x w p v, held w x -∗ cell p v ==∗
      held (publish machine x w) x ∗ cell p (encode (w,x))) /\
    (∀ x w, held w x ==∗ runtime (drop machine x w) None) /\
    (∀ why w, runtime w None ==∗
      let reply := abort machine why w in runtime reply.2 (Some reply.1)).

  Lemma machine_available : updates -> available implementation.
  Proof.
    intros (Hpin & Hprobe & Hwrite & Hdrop & Hsignal).
    rewrite /available. repeat split; apply realize_step.
    - iIntros (x w) "[%Hx Hw]". by iApply Hpin.
    - exact Hprobe.
    - iIntros ([p x] [w v]) "[Hx Hp]". by iApply (Hwrite with "Hx Hp").
    - exact Hdrop.
    - exact Hsignal.
  Qed.

  Lemma run_exact task w ps old :
    admissible eligible task -> space task <= length ps ->
    let result := execute machine task w in
    runtime w None -∗ cells cell ps old -∗
    run (interpret implementation task) ps (λ answer,
      ⌜answer = status result.1⌝ ∗ runtime result.2 (pending_error (status result.1)) ∗
      cells cell ps (patch encode old (writes result.1)))%I.
  Proof.
    iIntros (Hall Hlen result) "Hw Hps".
    iPoseProof (interpret_correct _ _ _ _ _ _ _ task Hall with "[]") as "H";
      first iApply implementation_spec.
    iSpecialize ("H" $! w [] [] ps old).
    iApply (run_wand with "(H [] Hw [] Hps)"); [done|by rewrite /cells /=|].
    iIntros (answer) "[_ Hreply]". iDestruct "Hreply" as (r after [Hr <-]) "[Hw Hps]".
    apply run_iff in Hr as [-> ->]. by iFrame.
  Qed.

  Theorem run_machine task w ps old :
    updates -> admissible eligible task -> space task <= length ps ->
    let result := execute machine task w in
    runtime w None -∗ cells cell ps old ==∗
      runtime result.2 (pending_error (status result.1)) ∗
      cells cell ps (patch encode old (writes result.1)).
  Proof.
    iIntros (Hupdates Hall Hspace result) "Hw Hps".
    iPoseProof (run_exact _ _ _ _ Hall Hspace with "Hw Hps") as "H".
    by iMod (realize_interpret implementation _ (machine_available Hupdates) ps _
      with "H") as (answer) "[_ $]".
  Qed.
End Updates.
