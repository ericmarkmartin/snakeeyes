From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed SnapshotIndex.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall Array Temporary.

Section Client.
  Context {Σ : gFunctors} {W O E A P H V I : Type}.
  Variable table : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : P -> A -> iProp Σ.
  Variable receiver owns : H -> O -> iProp Σ.
  Variable index : I -> Z -> Prop.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> H.
  Variable first : A -> effect W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Local Notation strong := (read_spec table runtime receiver owns index denotes live address
    ListPayload true).

  (* Keep only the new reference. The world-indexed borrowed address
     need not be valid in the world reached after releasing the list. *)
  Lemma run_index (invoke : binding Σ (H * I) V) h x i n mid (frame : iProp Σ) :
    index i n -> visible table mid x n ->
    strong invoke -∗ receiver h x -∗ frame -∗ runtime mid None -∗
    run_effect runtime (owned_binding denotes owns invoke) (h,i) (get table x n) mid
      (λ _ _, receiver h x ∗ frame)%I.
  Proof.
    iIntros (Hi [xs Hrow]) "#Hapi Hx Hframe Hw".
    iPoseProof ("Hapi" $! h i xs x mid n with "[//] [//] Hx Hw") as "H".
    iApply (run_wand invoke with "H"). iIntros (v) "[Hx H]".
    iDestruct "H" as (out last Hread) "[[_ Href] Hw]".
    iExists out. iSplitL "Href"; first by destruct out.
    iExists last. iFrame. iPureIntro. by exists xs.
  Qed.

  Definition index_post p input n w v :=
    (argument p input ∗ owned_post runtime denotes owns
       (temporary_index table first release input n w) v)%I.

  Lemma run_indexed make invoke drop p input i n w :
    index i n -> available table first input n w ->
    unary_spec runtime argument first (owned_binding denotes owns make) -∗
    strong invoke -∗ release_spec runtime denotes owns release drop -∗
    object_loan receiver owns test -∗ argument p input -∗ runtime w None -∗
    run make p (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ index_post p input n w z) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗
        run invoke (h,i) (λ r, ⌜∃ value, denotes r value⌝ ∗
          run drop v (λ _, index_post p input n w r))))%I.
  Proof.
    iIntros (Hi Hready) "#Hmake #Hget Hdrop Hloan Hp Hw".
    iApply (run_temporary runtime receiver owns denotes test release make invoke drop
      (λ h, (h,i)) p w (argument p input) (first input) (λ x, get table x n)
      (index_post p input n w) with "(Hmake Hp Hw) Hdrop Hloan [] []").
    - iIntros (h x mid Hfirst) "Hx Hp Hw".
      by iApply (run_index invoke h x i n mid _ Hi (Hready x mid Hfirst) with "Hget Hx Hp Hw").
    - iIntros (r) "Hp Hout". by iFrame.
  Qed.
End Client.
