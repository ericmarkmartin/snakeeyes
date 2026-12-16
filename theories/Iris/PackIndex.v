From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed PackIndex.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall Array OptionalObject
  Temporary.

Section Projection.
  Context {Σ : gFunctors} {W O E H I V A : Type}.
  Variable table : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owns : H -> O -> iProp Σ.
  Variable index : I -> Z -> Prop.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> H.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable keep : iProp Σ.
  Variable first : effect W O E.
  Variable items : list O.
  Local Notation reads := (read_spec table runtime receiver owns index denotes live address
    TuplePayload false).
  Local Notation promotes := (promote_spec runtime denotes owns live address).

  (* Before releasing the temporary the index operation must produce
     a strong result. A borrowed address would only describe the world
     at the instant of the successful lookup. *)
  Lemma run_read get retain h x i n mid :
    index i n -> contents table TuplePayload mid x = Some items ->
    reads get -∗ promotes retain -∗ receiver h x -∗ keep -∗ runtime mid None -∗
    run_effect runtime (owned_binding denotes owns (acquire get retain)) (h,i)
      (read_index table items n) mid (λ _ _, receiver h x ∗ keep).
  Proof.
    iIntros (Hi Hitems) "Hget Hretain Hx Hk Hw".
    iPoseProof (run_promote table runtime receiver owns index denotes live address
      TuplePayload get retain h i items x mid n Hi Hitems with "Hget Hretain Hx Hw") as "H".
    iApply (run_wand get with "H"). iIntros (v) "H".
    iApply (run_wand retain with "H"). iIntros (r) "[Hx H]".
    iDestruct "H" as (out after Hread) "H". iEval (rewrite -result_reference_equiv) in "H".
    iDestruct "H" as "[Href Hw]". iExists out. iFrame "Href".
    iExists after. by iFrame.
  Qed.

  Definition post n w v :=
    (keep ∗ owned_post runtime denotes owns (project table first release items n w) v)%I.

  Lemma run_projection (make : binding Σ A V) get retain drop p i n w :
    index i n -> reveals table first items w ->
    run_effect runtime (owned_binding denotes owns make) p first w (λ _ _, keep) -∗
    reads get -∗ promotes retain -∗ release_spec runtime denotes owns release drop -∗
    object_loan receiver owns test -∗
    run make p (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ post n w z) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗ run get (h,i)
        (λ ptr, run retain ptr
          (λ r, ⌜∃ value, denotes r value⌝ ∗ run drop v (λ _, post n w r)))))%I.
  Proof.
    iIntros (Hi Hok) "Hfirst #Hget #Hretain Hdrop Hloan".
    iApply (run_temporary runtime receiver owns denotes test release make
      (acquire get retain) drop (λ h, (h,i)) p w keep first
      (λ _, read_index table items n) (post n w) with "Hfirst Hdrop Hloan [] []").
    - iIntros (h x mid Hpack) "Hx Hk Hw".
      by iApply (run_read get retain h x i n mid Hi (Hok _ _ Hpack)
        with "Hget Hretain Hx Hk Hw").
    - iIntros (v) "Hk Hpost". by iFrame.
  Qed.
End Projection.
