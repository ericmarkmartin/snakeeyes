From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text AsciiConversion Raise Errno.
From SnakeEyes.Iris Require Import Contract Reference Raise AsciiConversion.

Section Errno.
  Context {Σ : gFunctors} {W O E H N : Type}.
  Variable model : errno_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable errno : Z -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable live : H -> option O -> iProp Σ.
  Variable filename : N -> option text -> iProp Σ.

  (* The error number at entry selects the operation. No particular
     value is promised after callbacks or temporary cleanup. *)
  Definition before {P X} (read : P -> X -> iProp Σ) p (x : X * Z) :=
    (read p x.1 ∗ errno x.2)%I.
  Definition restored {P X} (read : P -> X -> iProp Σ) p (x : X * Z) :=
    (read p x.1 ∗ ∃ n, errno n)%I.

  Definition with_errno {P X} (read : P -> X -> iProp Σ) (action : X -> Z -> raising W E) :=
    raise_spec runtime (before read) (restored read) (λ x, action x.1 x.2).

  Definition plain_spec := with_errno receiver (λ cls n, set_errno model cls n NoFile).

  Definition filename_spec :=
    with_errno (λ p x, receiver p.1 x.1 ∗ filename p.2 x.2)%I
      (λ x n, set_filename model x.1 n x.2).

  Definition path_spec :=
    with_errno (λ p x, receiver p.1 x.1 ∗ live p.2 x.2)%I
      (λ x n, set_errno model x.1 n (single x.2)).

  Definition paths (p q : H) (names : files O) : iProp Σ :=
    match names with
    | NoFile => (live p None ∗ live q None)%I
    | One x => (live p (Some x) ∗ live q None)%I
    | Both x y => (live p (Some x) ∗ live q (Some y))%I
    end.

  Definition pair_spec :=
    with_errno (λ p x, receiver p.1.1 x.1 ∗ paths p.1.2 p.2 x.2)%I
      (λ x n, set_errno model x.1 n x.2).

  Context {P V S R : Type}.
  Variable half erange : Z.
  Variable read : P -> text -> iProp Σ.
  Variable slot : S -> iProp Σ.
  Variable written : S -> P -> nat -> iProp Σ.
  Variable radix : V -> Z -> Prop.
  Variable reference : option E -> R -> iProp Σ.

  Definition conversion_post p input h cls w v : iProp Σ :=
    (read p input ∗ receiver h cls ∗ (∃ final, errno final) ∗
     ∃ e after, ⌜set_errno model cls erange NoFile w e after⌝ ∗
        reference (Some e) v ∗ runtime after None)%I.

  Lemma run_conversion scan entry take p input v h cls old w :
    radix v 10 -> overflow (parse half SignedLong 10 input) = true ->
    parse_spec half read slot written radix errno erange SignedLong scan -∗
    plain_spec entry -∗ take_spec runtime reference take -∗
    read p input -∗ receiver h cls -∗ errno old -∗ runtime w None -∗
    run scan (p,None,v) (λ _, run entry h (λ _,
      run take tt (conversion_post p input h cls w))).
  Proof.
    iIntros (Hv Hover) "#Hscan Hentry Htake Hp Hh Herr Hw".
    iPoseProof ("Hscan" $! p None v input 10 old with "[] Hp [] Herr") as "Hcall".
    { iPureIntro. split; [assumption|]. right. lia. }
    { done. }
    iApply (run_wand with "Hcall"). iIntros (n) "(_ & Hp & _ & Herr)".
    iEval (rewrite /error_after Hover) in "Herr".
    iPoseProof (run_capture runtime (before receiver) (restored receiver)
      (λ x, set_errno model x.1 x.2 NoFile) reference entry take h (cls,erange) w
      with "Hentry Htake [Hh Herr] Hw") as "Hcall"; first by iFrame.
    iApply (run_wand with "Hcall"). iIntros (_) "Htake".
    iApply (run_wand with "Htake"). iIntros (v') "[[$ $] $]". done.
  Qed.
End Errno.
