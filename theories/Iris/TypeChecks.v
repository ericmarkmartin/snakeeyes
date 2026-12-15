From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls TypeChecks.
From SnakeEyes.Iris Require Import Contract Calls Effects Reference ObjectCall Keyed CollectionCall
  Temporary.

Section TypeChecks.
  Context {Σ : gFunctors} {W O E H V : Type}.
  Variable model : call_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.

  Definition test_spec kind :=
    keyed_spec runtime receiver receiver (λ _ _ _, True%type) (test_type model kind).

  (* The raw subtype and flags operations require validated types.
     Neither invokes Python code. *)
  Definition subtype_spec (entry : binding Σ (H * H) bool) : iProp Σ :=
    (□ ∀ p q x y w, ⌜is_type model w x⌝ -∗ ⌜is_type model w y⌝ -∗
       receiver p x -∗ receiver q y -∗ runtime w None -∗
       run entry (p,q) (λ b, receiver p x ∗ receiver q y ∗
         ⌜b = subtype model w x y⌝ ∗ runtime w None))%I.

  Definition flags_spec (entry : binding Σ H Z) : iProp Σ :=
    (□ ∀ p x w, ⌜is_type model w x⌝ -∗ receiver p x -∗ runtime w None -∗
      run entry p (λ z, receiver p x ∗ ⌜z = flags model w x⌝ ∗ runtime w None))%I.

  Definition field_spec field := collection_spec runtime receiver (is_type model)
    (field_call model field).

  Variable owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable release_type : O -> option E -> W -> W -> Prop.

  Definition inspect_post field p x w r :=
    (receiver p x ∗ owned_post runtime denotes owns
      (inspect_type model release_type field x w) r)%I.

  Lemma run_inspect_type make get drop field p x w :
    generic_type_spec model runtime receiver (owned_binding denotes owns make) -∗
    field_spec field (owned_binding denotes owns get) -∗
    release_spec runtime denotes owns release_type drop -∗ object_loan receiver owns test -∗
    receiver p x -∗ runtime w None -∗
    run make p (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ inspect_post field p x w z) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗ run get h (λ r,
        ⌜∃ value, denotes r value⌝ ∗ run drop v (λ _, inspect_post field p x w r))))%I.
  Proof.
    iIntros "#Hmake #Hget Hdrop Hloan Hp Hw".
    iPoseProof ("Hmake" with "Hp Hw") as "H".
    iApply (run_temporary runtime receiver owns denotes test release_type make get drop
      id p w (receiver p x) (type_action model x) (field_call model field)
      (inspect_post field p x w) with "H Hdrop Hloan [] []").
    - iIntros (h cls mid Htype) "Hcls Hp Hw".
      destruct Htype as [Hcls [Heq ->]]. injection Heq as ->.
      iPoseProof ("Hget" with "[//] Hcls Hw") as "H".
      iApply (run_wand (owned_binding denotes owns get) with "H").
      iIntros (out) "H". iDestruct "H" as (after Hfield) "[Hcls Hw]".
      iExists after. by iFrame.
    - iIntros (r) "Hp H". iFrame "Hp". iDestruct "H" as (out after Hchain) "Hr".
      iExists out, after. iFrame "Hr". iPureIntro.
      destruct Hchain as [[cls|e] [mid [[Htype [Heq ->]] Hstep]]]; last discriminate.
      injection Heq as ->. by split.
  Qed.
End TypeChecks.

Section Routes.
  Context {Σ : gFunctors} {W O E H : Type} `{!EqDecision O}.
  Variable m : check_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.

  Lemma run_exact_instance api p q x cls w :
    actual_type (base m) w x = cls ->
    test_spec (tested_calls m) runtime receiver InstanceTest api -∗
    receiver p x -∗ receiver q cls -∗ runtime w None -∗
    run api (p,q) (λ out, ⌜out = Returned true⌝ ∗
      receiver p x ∗ receiver q cls ∗ runtime w None)%I.
  Proof.
    iIntros (Hcls) "Hapi Hp Hq Hw".
    iApply (run_keyed with "Hapi Hp Hq Hw"); first done.
    iIntros (out after Hstep) "Hp Hq Hw".
    destruct (exact_instance m x cls w out after Hcls Hstep) as [-> ->]. by iFrame.
  Qed.

  Lemma run_plain_subclass api p q x cls w :
    actual_type (base m) w cls = metatype m -> is_type (base m) w x ->
    test_spec (tested_calls m) runtime receiver SubclassTest api -∗
    receiver p x -∗ receiver q cls -∗ runtime w None -∗
    run api (p,q) (λ out, ⌜out = Returned (subtype (base m) w x cls)⌝ ∗
      receiver p x ∗ receiver q cls ∗ runtime w None)%I.
  Proof.
    iIntros (Hmeta Hx) "Hapi Hp Hq Hw".
    iApply (run_keyed with "Hapi Hp Hq Hw"); first done.
    iIntros (out after Hstep) "Hp Hq Hw".
    destruct (plain_subclass m x cls w out after Hmeta Hx Hstep) as [-> ->]. by iFrame.
  Qed.
End Routes.
