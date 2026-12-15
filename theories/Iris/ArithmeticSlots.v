From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Operators OperatorSlots OperatorDispatch
  Methods MethodComparison MethodArithmetic ArithmeticSlots.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods Operators OperatorPhase
  OperatorDispatch MethodComparison MethodInvocation ComparisonResult MethodArithmetic.

Section Arithmetic.
  Context {Σ : gFunctors} `{Countable Id} {W Slot S E : Type}.
  Variable methods : method_model W Id Slot E.
  Variable protocol : numeric_protocol W Id E.
  Variable wrapper : S -> option mode.
  Variable base : arithmetic_slots W Id S E.
  Variable request : binary_request.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation args := (Id * Id)%type.
  Local Notation result := (api_result (option Id) E).
  Local Notation attempt := (binding Σ args result).
  Local Notation refs := (success_refs (accepted_ref hold)).
  Local Notation loan := (binary_loans (logical_receiver hold)).
  Local Notation slot := (binary_method_slot methods protocol wrapper base request).
  Local Notation method := (requested_method request).

  (* Native slots retain their reachability condition. A known shared
     wrapper can also be invoked after its type's slots have changed. *)
  Definition native_binary s :=
    match wrapper s with
    | Some Ordinary => False
    | Some InPlace => match request with Binary _ InPlace => False | _ => True end
    | None => True
    end.

  Definition binary_methods (ordinary inplace : attempt) (native : S -> attempt) s : attempt :=
    match wrapper s with
    | Some Ordinary => ordinary
    | Some InPlace => match request with Binary _ InPlace => inplace | _ => native s end
    | None => native s
    end.

  Context {T : Type}.
  Variable tag : args -> W -> T.
  Variable order : T -> list S.
  Variable ready : args -> W -> Prop.
  Local Notation stage := (Stage tag order (λ a : args, slot a.1 a.2)).

  Definition native_binary_spec (native : S -> attempt) : iProp Σ :=
    (□ ∀ x y s w, ⌜native_binary s⌝ -∗ ⌜at_slot stage ready (x,y) s w⌝ -∗
      hold x -∗ hold y -∗ runtime w None -∗
      run_effect runtime (native s) (x,y) (call_numeric base request x y s) w
        (λ out _, hold x ∗ hold y ∗ refs out))%I.

  Lemma implement_binary_slots ordinary inplace native :
    attempt_spec runtime hold (arithmetic_attempt methods protocol method) ordinary -∗
    (□ (⌜exists op, request = Binary op InPlace⌝ -∗
      attempt_spec runtime hold (inplace_attempt methods protocol method) inplace)) -∗
    native_binary_spec native -∗
    selected_slots_spec runtime loan hold ready stage (binary_methods ordinary inplace native).
  Proof.
    iIntros "#Hordinary #Hinplace #Hnative !>" ([p q] [x y] s w Hreach) "[[%Hp Hx] [%Hq Hy]] Hw".
    simpl in Hp, Hq. subst p q.
    iAssert (run_effect runtime (binary_methods ordinary inplace native s) (x,y)
      (slot x y s) w (λ out _, hold x ∗ hold y ∗ refs out)%I) with "[Hx Hy Hw]" as "Hslot".
    { iEval (rewrite /native_binary) in "Hnative".
      rewrite /binary_methods /binary_method_slot. destruct (wrapper s) as [[|]|] eqn:Hs.
      - by iApply ("Hordinary" with "Hx Hy Hw").
      - destruct request as [op [|]|].
        + iApply ("Hnative" with "[] [//] Hx Hy Hw"). by rewrite Hs.
        + iApply ("Hinplace" with "[] Hx Hy Hw"). by iPureIntro; eexists.
        + iApply ("Hnative" with "[] [//] Hx Hy Hw"). by rewrite Hs.
      - iApply ("Hnative" with "[] [//] Hx Hy Hw"). by rewrite Hs. }
    iApply (run_effect_wand with "Hslot").
    iIntros (out after _) "(Hx & Hy & Hrefs)". by iFrame.
  Qed.
End Arithmetic.

Section Power.
  Context {Σ : gFunctors} `{Countable Id} {W Slot S E : Type}.
  Variable methods : method_model W Id Slot E.
  Variable protocol : numeric_protocol W Id E.
  Variable wrapper : S -> option mode.
  Variable powers : power_slots W Id S E.
  Variable none : Id.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation args := (Id * Id * Id)%type.
  Local Notation result := (api_result (option Id) E).
  Local Notation attempt := (binding Σ (Id * Id) result).
  Local Notation power := (binding Σ args result).
  Local Notation refs := (success_refs (accepted_ref hold)).
  Local Notation loan := (power_loans (logical_receiver hold)).
  Local Notation slot := (method_power_slot methods protocol wrapper powers none).
  Local Notation ordinary := (arithmetic_attempt methods protocol PowerMethod).
  Local Notation inplace := (inplace_attempt methods protocol PowerMethod).
  Local Notation full := (full_power methods protocol).
  Local Notation required := (required_numeric methods protocol
    (numeric_name PowerMethod ForwardMethod)).
  Local Notation outcomes := (numeric_results protocol).
  Local Notation shared := (uses_shared_slot protocol PowerMethod).

  Definition power_attempt_spec (action : Id -> Id -> Id -> effect W (option Id) E)
      (entry : power) : iProp Σ :=
    (□ ∀ x y z w, hold x -∗ hold y -∗ hold z -∗ runtime w None -∗
      run_effect runtime entry (x,y,z) (action x y z) w
        (λ out _, hold x ∗ hold y ∗ hold z ∗ refs out))%I.

  Definition power_read_spec (read : binding Σ Id bool) : iProp Σ :=
    (□ ∀ x w, hold x -∗ runtime w None -∗ run read x (λ b,
      ⌜b = shared w x⌝ ∗ hold x ∗ runtime w None))%I.

  Definition modulus_args (a : args) := (a.1.1,[a.1.2;a.2]).
  Definition full_binding (read : binding Σ Id bool)
      (call : binding Σ (Id * list Id) (api_result Id E))
      (inspect : binding Σ Id result) (decline : binding Σ unit result) : power.
  Proof.
    refine {| run := λ a Φ, run read a.1.1 (λ b,
      if b then run (chain_binding call inspect) (modulus_args a) Φ
      else run decline tt Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([|]) "H"; by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_full_power read call inspect decline :
    power_read_spec read -∗ invocation_spec runtime hold required call -∗
    inspect_spec outcomes runtime hold inspect -∗ decline_spec outcomes runtime hold decline -∗
    power_attempt_spec full (full_binding read call inspect decline).
  Proof.
    iIntros "#Hread #Hcall #Hinspect #Hdecline !>" (x y z w) "Hx Hy Hz Hw".
    iApply (run_wand read with "(Hread Hx Hw)"). iIntros (b) "(-> & Hx & Hw)".
    rewrite /full_power. destruct (shared w x).
    - iPoseProof ("Hcall" $! x [y;z] w with "Hx [Hy Hz] Hw") as "H"; first by iFrame.
      iApply (run_chain runtime call inspect (x,[y;z]) (required x [y;z])
        (inspect_result outcomes) w _ _ with "H []").
      + iIntros (e mid _) "(Hx & [Hy [Hz _]] & _)". by iFrame.
      + iIntros (v mid _) "(Hx & [Hy [Hz _]] & Hv) Hw".
        iApply (run_effect_wand with "(Hinspect Hv Hw)").
        iIntros (out after _) "Hrefs". by iFrame.
    - iApply (run_effect_wand with "(Hdecline Hw)").
      iIntros (out after _) "Hrefs". by iFrame.
  Qed.

  (* The in-place wrapper accepts a ternary slot call but lends only
     the exponent to the selected method. Frame the modulus throughout. *)
  Lemma frame_modulus (action : Id -> Id -> effect W (option Id) E) entry :
    attempt_spec runtime hold action entry -∗
    power_attempt_spec (λ x y _, action x y) (reindex_binding entry fst).
  Proof.
    iIntros "#H !>" (x y z w) "Hx Hy Hz Hw".
    iApply (run_effect_wand runtime entry (x,y) (action x y) w
      (λ out _, hold x ∗ hold y ∗ refs out)%I with "(H Hx Hy Hw)").
    iIntros (out after _) "(Hx & Hy & Hrefs)". by iFrame.
  Qed.

  Definition power_methods (binary update : attempt) (ternary : power)
      (native : S -> power) s : power :=
    match wrapper s with
    | Some Ordinary => dependent_binding (λ a : args,
        if bool_decide (a.2 = none) then reindex_binding binary fst else ternary)
    | Some InPlace => reindex_binding update fst
    | None => native s
    end.

  Context {T : Type}.
  Variable tag : args -> W -> T.
  Variable order : T -> list S.
  Variable ready : args -> W -> Prop.
  Local Notation stage := (Stage tag order (λ a : args, slot a.1.1 a.1.2 a.2)).

  Definition native_power_spec (native : S -> power) : iProp Σ :=
    (□ ∀ x y z s w, ⌜wrapper s = None⌝ -∗ ⌜at_slot stage ready (x,y,z) s w⌝ -∗
      hold x -∗ hold y -∗ hold z -∗ runtime w None -∗
      run_effect runtime (native s) (x,y,z) (call_power powers x y z s) w
        (λ out _, hold x ∗ hold y ∗ hold z ∗ refs out))%I.

  Lemma implement_power_slots binary update ternary native :
    attempt_spec runtime hold ordinary binary -∗ attempt_spec runtime hold inplace update -∗
    power_attempt_spec full ternary -∗ native_power_spec native -∗
    selected_slots_spec runtime loan hold ready stage (power_methods binary update ternary native).
  Proof.
    iIntros "#Hbinary #Hupdate #Hfull #Hnative".
    iPoseProof (frame_modulus ordinary binary with "Hbinary") as "#Hpair".
    iPoseProof (frame_modulus inplace update with "Hupdate") as "#Hshort".
    iIntros "!>" ([[p q] r] [[x y] z] s w Hreach) "[[%Hp Hx] [[%Hq Hy] [%Hr Hz]]] Hw".
    simpl in Hp, Hq, Hr. subst p q r.
    iAssert (run_effect runtime (power_methods binary update ternary native s) (x,y,z)
      (slot x y z s) w (λ out _, hold x ∗ hold y ∗ hold z ∗ refs out)%I)
      with "[Hx Hy Hz Hw]" as "Hslot".
    { rewrite /power_methods /method_power_slot. destruct (wrapper s) as [[|]|] eqn:Hs.
      - rewrite /run_effect /dependent_binding /=. case_bool_decide.
        + by iApply ("Hpair" with "Hx Hy Hz Hw").
        + by iApply ("Hfull" with "Hx Hy Hz Hw").
      - by iApply ("Hshort" with "Hx Hy Hz Hw").
      - by iApply ("Hnative" with "[//] [//] Hx Hy Hz Hw"). }
    iApply (run_effect_wand with "Hslot").
    iIntros (out after _) "(Hx & Hy & Hz & Hrefs)". by iFrame.
  Qed.
End Power.
