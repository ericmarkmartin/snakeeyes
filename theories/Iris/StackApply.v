From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects BuildValue BuildDrain BuildStack VariadicCalls StackCall.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods BuildJob BuildDrain BuildCollect BuildStack.

(* Keep the target and all arguments rooted across dispatch. A sole
   tuple is expanded in the world after the last conversion. Releases
   use the original stack, including the tuple itself in that case. *)
Section Apply.
  Context {Σ : gFunctors} {W Key Slot E : Type} `{Countable Id}.
  Variable m : variadic_model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable svc : services Σ Id E.
  Local Notation core := (builder m).
  Local Notation result := (api_result Id E).
  Local Notation held xs := (private hold xs 0).

  Lemma release_stack_roots xs err w :
    drop_spec core runtime hold svc -∗ held xs -∗ runtime w err -∗
    run (release_all svc xs) tt (λ _, ∃ after,
      ⌜release_stack m xs err w after⌝ ∗ runtime after err).
  Proof.
    iIntros "#Hdrop". iInduction xs as [|x rest] "IH" forall (w); iIntros "Hx Hw".
    - iExists w. by iFrame.
    - iDestruct "Hx" as "[Hx Hr]". iApply (run_wand with "(Hdrop Hx Hw)").
      iIntros (_) "H". iDestruct "H" as (mid Hd) "Hw".
      iApply (run_wand with "(IH Hr Hw)"). iIntros (_) "H".
      iDestruct "H" as (after Hr) "Hw". iExists after. iFrame. iPureIntro. by exists mid.
  Qed.

  Variable f : Id.
  Variable target : iProp Σ.
  Variable vector : binding Σ (list Id) result.

  Definition vector_spec :=
    (□ ∀ xs w, held xs -∗ target -∗ runtime w None -∗
      run_effect runtime vector xs (objects m f (expand m w xs)) w
        (λ out _, held xs ∗ target ∗ success_refs hold out))%I.

  Definition complete xs := invoke vector xs (λ out,
    invoke (release_all svc xs) tt (λ _, finish out)).

  Theorem finish_ready :
    drop_spec core runtime hold svc -∗ vector_spec -∗
    complete_spec (apply_stack m f) runtime hold (private hold) complete target.
  Proof.
    iIntros "#Hdrop #Hvector !>" (xs w) "Hx Hf Hw".
    iApply (run_wand with "(Hvector Hx Hf Hw)"). iIntros (out) "H".
    iDestruct "H" as (mid Hcall) "[(Hx & Hf & Hr) Hw]".
    iPoseProof (release_stack_roots xs (pending out) mid with "Hdrop Hx Hw") as "H".
    iApply (run_wand with "H"). iIntros (_) "H".
    iDestruct "H" as (after Hdrop) "Hw". iExists after.
    iFrame. iPureIntro. by exists mid.
  Qed.

  Variable replace : E -> E -> W -> W -> Prop.
  Variable raised : E -> iProp Σ.
  Local Notation task := (job Σ W Id E).

  Theorem prepare jobs :
    BuildDrain.spec core replace runtime hold raised svc -∗ vector_spec -∗
    prepared runtime hold jobs -∗ target -∗
    ready runtime hold (stacked core replace svc (apply_stack m f) complete target jobs).
  Proof.
    iIntros "#Hsvc #Hvec Hjobs Hf". iPoseProof "Hsvc" as "(_ & _ & _ & #Hdrop)".
    iApply (prepare_stack core replace runtime hold raised svc (apply_stack m f)
      complete target jobs with "Hsvc [] Hjobs Hf").
    by iApply finish_ready.
  Qed.
End Apply.
