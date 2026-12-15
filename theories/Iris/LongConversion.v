From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Integral LongLiteral LongConversion.
From SnakeEyes.Iris Require Import Contract Reference ObjectCall.
Local Open Scope Z_scope.

Section LongConversion.
  Context {Σ : gFunctors} {W O E B A S V : Type}.
  Variable model : long_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable name : B -> text -> iProp Σ.
  Variable slot : A -> B -> S -> option nat -> iProp Σ.
  Variable radix : V -> Z -> Prop.
  Local Notation result := (api_result O E).

  Definition info_spec (entry : binding Σ unit result) : iProp Σ :=
    (□ ∀ w, runtime w None -∗ run entry tt (λ out, ∃ after,
      ⌜get_info model w out after⌝ ∗ runtime after (pending_error out)))%I.

  Definition parse_spec (entry : binding Σ (B * A * V) result) : iProp Σ :=
    (□ ∀ p q v input old base w, ⌜radix v base⌝ -∗ name p input -∗
      slot q p old None -∗ runtime w None -∗
      run entry (p,q,v) (λ out, name p input ∗ ∃ after written,
        ⌜from_string model input base w out after written⌝ ∗
        slot q p old written ∗ runtime after (pending_error out)))%I.

  Definition decimal_result input (out : result) after :=
    match out with
    | Raised _ => True
    | Returned x => exists n, evaluate 10 input = Some n /\
                       integer_payload (integers model) after x = Some n
    end.

  Lemma run_decimal entry p q v input old lit w :
    parse 10 input = Parsed lit -> count lit <= 6000 -> radix v 10 ->
    parse_spec entry -∗ name p input -∗ slot q p old None -∗ runtime w None -∗
    run entry (p,q,v) (λ out, name p input ∗ ∃ after written,
      ⌜decimal_result input out after⌝ ∗ slot q p old written ∗
      runtime after (pending_error out))%I.
  Proof.
    iIntros (Hparse Hcount Hv) "#Hapi Hp Hq Hw".
    iPoseProof ("Hapi" $! p q v input old 10 w with "[//] Hp Hq Hw") as "Hcall".
    iApply (run_wand with "Hcall"). iIntros (out) "[$ H]".
    iDestruct "H" as (after written Hout) "[Hq Hw]".
    iExists after, written. iFrame. iPureIntro. destruct out; last done.
    eapply small_decimal; eassumption.
  Qed.
End LongConversion.

Section Pointers.
  Context {Σ : gFunctors} {W O E P H S V : Type}.
  Variable model : long_model W O E.
  Variable half : Z.
  Variable runtime : W -> option E -> iProp Σ.
  Variable access : P -> Z -> S -> iProp Σ.
  Variable origin : O -> P -> iProp Σ.
  Variable receiver owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable numeric : V -> api_result Z E -> Prop.
  Variable exact : V -> P -> Prop.
  Variable test : H -> iProp Σ.

  Definition from_spec (entry : binding Σ P (api_result O E)) : iProp Σ :=
    (□ ∀ p n storage w, ⌜0 <= n < 2 * half⌝ -∗ access p n storage -∗ runtime w None -∗
      run entry p (λ out, access p n storage ∗ ∃ after,
        ⌜from_pointer model n w out after⌝ ∗ runtime after (pending_error out) ∗
        match out with Returned x => origin x p | Raised _ => emp end))%I.

  (* Numeric conversion does not grant permission to dereference an
     address. A successful zero and an error both encode NULL. *)
  Definition as_spec (entry : binding Σ H V) : iProp Σ :=
    (□ ∀ h x w, receiver h x -∗ runtime w None -∗
      run entry h (λ v, receiver h x ∗ ∃ out after,
        ⌜as_pointer model half x w out after ∧ numeric v out⌝ ∗
        runtime after (pending_error out)))%I.

  (* An additional binding guarantee for integer objects created from
     pointers. Reconstructing provenance requires the origin witness
     and access to the original allocation at the time of recovery. *)
  Definition recover_spec (entry : binding Σ H V) : iProp Σ :=
    (□ ∀ h x p n storage w,
      ⌜0 <= n < 2 * half ∧ integer_payload (integers model) w x = Some n⌝ -∗
      receiver h x -∗ access p n storage -∗ origin x p -∗ runtime w None -∗
      run entry h (λ v, ⌜exact v p⌝ ∗ receiver h x ∗ access p n storage ∗
        origin x p ∗ runtime w None))%I.

  Definition borrow_integer : iProp Σ :=
    (□ ∀ h x, owns h x -∗ test h ∗ receiver h x ∗ (receiver h x -∗ owns h x))%I.

  Definition restored p n storage w (out : api_result Z E) : iProp Σ :=
    (access p n storage ∗ ∃ after, ⌜roundtrip model half n w out after⌝ ∗
      runtime after (pending_error out))%I.

  Lemma run_roundtrip make take drop p n storage w :
    0 <= n < 2 * half ->
    from_spec (owned_binding denotes owns make) -∗ recover_spec take -∗
    release_spec runtime denotes owns (release model) drop -∗ borrow_integer -∗
    access p n storage -∗ runtime w None -∗
    run make p (λ v,
      (⌜denotes v None⌝ ∗ ∃ e, restored p n storage w (Raised e)) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗
        run take h (λ ptr, ⌜exact ptr p⌝ ∗
          run drop v (λ _, restored p n storage w (Returned n)))))%I.
  Proof.
    iIntros (Hn) "#Hmake #Htake #Hdrop #Hborrow Hp Hw".
    iPoseProof ("Hmake" $! p n storage w with "[//] Hp Hw") as "Hcall".
    iApply (run_wand make with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & Hp & H)".
    iDestruct "H" as (mid Hmake) "[Hw Horigin]".
    destruct out as [x|e].
    - iRight. iDestruct "Href" as (h Hptr) "Howned".
      iDestruct ("Hborrow" with "Howned") as "(Htest & Hx & Hback)".
      iExists h. iFrame "Htest". iSplit; first done.
      have Hpayload := proj2 (proj2 Hmake).
      iPoseProof ("Htake" $! h x p n storage mid with "[] Hx Hp Horigin Hw") as "Hcall";
        first done.
      iApply (run_wand with "Hcall"). iIntros (ptr) "($ & Hx & Hp & _ & Hw)".
      iDestruct ("Hback" with "Hx") as "Howned".
      iPoseProof ("Hdrop" $! v (Some x) mid None with "[Howned] Hw") as "Hcall";
        first (iExists h; by iFrame).
      iApply (run_wand with "Hcall"). iIntros (ignored) "H".
      iDestruct "H" as (after Hrelease) "Hw". iFrame "Hp". iExists after. iFrame.
      iPureIntro. exists (Returned x), mid. split; [assumption|]. exists mid. split; last done.
      apply (proj2 (known_pointer model half n x mid (Returned n) mid Hn Hpayload)). done.
    - iLeft. iFrame "Href". iExists e. iFrame "Hp". iExists mid. iFrame.
      iPureIntro. by exists (Raised e), mid.
  Qed.
End Pointers.
