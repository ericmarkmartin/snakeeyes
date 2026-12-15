From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Reference.

(* Some runtime calls always leave a normalized exception pending.
   The binding checks their distinguished return value. *)
Section Raise.
  Context {Σ : gFunctors} {W E Arg Input : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : Arg -> Input -> iProp Σ.
  Variable restored : Arg -> Input -> iProp Σ.
  Variable raise : Input -> W -> E -> W -> Prop.

  Definition pending_post (x : Input) (w : W) : iProp Σ :=
    (∃ e after, ⌜raise x w e after⌝ ∗ runtime after (Some e))%I.

  Definition raise_spec (entry : binding Σ Arg unit) : iProp Σ :=
    (□ ∀ p x w, argument p x -∗ runtime w None -∗
       run entry p (λ _, restored p x ∗ pending_post x w))%I.

  Context {V : Type}.
  Variable reference : option E -> V -> iProp Σ.

  Definition capture_post (p : Arg) (x : Input) (w : W) (v : V) : iProp Σ :=
    (restored p x ∗ ∃ e after,
      ⌜raise x w e after⌝ ∗ reference (Some e) v ∗ runtime after None)%I.

  Lemma run_capture entry take p x w :
    raise_spec entry -∗ take_spec runtime reference take -∗
    argument p x -∗ runtime w None -∗
    run entry p (λ _, run take tt (capture_post p x w)).
  Proof.
    iIntros "#Hentry #Htake Hp Hw".
    iApply (run_wand with "(Hentry Hp Hw)"). iIntros (_) "[Hp H]".
    iDestruct "H" as (e after He) "Hw".
    iApply (run_wand with "(Htake Hw)"). iIntros (v) "[Href Hw]".
    iFrame "Hp". iExists e, after. by iFrame.
  Qed.
End Raise.
