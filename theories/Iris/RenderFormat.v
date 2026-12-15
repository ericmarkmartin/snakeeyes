From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs Methods
  MethodArithmetic Representation MethodRender.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods MethodComparison
  MethodInvocation RootedOperation Publication OperatorPhase ObjectCall Loan MethodRender.
Require SnakeEyes.Iris.Representation.

Section Rendering.
  Context {Σ : gFunctors} {W Slot E : Type} `{Countable Id}.
  Variable profile : render_profile W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation model := (method_render profile).
  Local Notation methods := (bound_methods profile).
  Local Notation result := (api_result Id E).
  Local Notation value := (binding Σ Id result).
  Local Notation refs := (success_refs hold).

  Local Notation args := (Id * option Id)%type.
  Local Notation actuals := (Id * Id)%type.
  Local Notation supplied := (pair_loan hold hold).
  Local Notation inputs := (pair_loan hold (accepted_ref hold)).
  Local Notation invocation := (binding Σ (Id * list Id) result).

  (* _PyObject_LookupSpecial always binds the descriptor, so the
     format specifier is the sole explicit argument of the call. *)
  Definition checked_binding (invoke : Id -> invocation) (check : Id -> value)
      : binding Σ actuals result :=
    dependent_binding (λ a, reindex_binding (chain_binding (invoke a.2) (check a.2))
      (λ b, (b.1,[b.2]))).

  Definition checked_format (a : actuals) :=
    checked_call model (FormatMethod a.2) a.1.

  Lemma implement_checked invoke check :
    (□ ∀ s, invocation_spec runtime hold
      (required_method profile (FormatMethod s) format_name) (invoke s)) -∗
    (□ ∀ s, validation_spec profile runtime hold (FormatMethod s) (check s)) -∗
    loan_operation runtime supplied hold checked_format (checked_binding invoke check).
  Proof.
    iIntros "#Hinvoke #Hcheck !>" ([x s] w) "[Hx Hs] Hw".
    iPoseProof ("Hinvoke" $! s x [s] w with "Hx [Hs] Hw") as "H"; first by iFrame.
    iApply (run_chain runtime (invoke s) (check s) (x,[s])
      (required_method profile (FormatMethod s) format_name x [s])
      (validate model (FormatMethod s)) w _ (λ out _, supplied (x,s) ∗ refs out)%I with "H [] []").
    - iIntros (e after _) "(Hx & [Hs _] & _)". rewrite /pair_loan /=. by iFrame.
    - iIntros (obj mid _) "(Hx & [Hs _] & Ho) Hw".
      iApply (run_effect_frame with "[Hx Hs] (Hcheck Ho Hw)"). by iFrame.
  Qed.

  Definition argument (a : option Id) (s : Id) : iProp Σ :=
    (⌜s = spec_object profile a⌝ ∗ accepted_ref hold a)%I.

  (* The omitted format specifier uses a pre-existing valid empty
     string. The proof of the loan includes restoration of that source. *)
  Lemma supply_empty (empty : binding Σ unit Id) :
    loan_spec runtime (λ _ s, ⌜s = empty_spec model⌝)%I hold empty -∗
    loan_spec runtime argument hold (optional_binding identity_binding empty).
  Proof.
    iIntros "#Hempty !>" ([obj|] s w) "[-> Ha] Hw".
    - iFrame "Hw Ha". iSplit; first done. iIntros "Ho". by iFrame.
    - iApply (run_wand empty with "(Hempty [] Hw)"); first by iPureIntro.
      iIntros (x) "(-> & Ho & Hclose & Hw)". iFrame.
      iSplit; first done. iIntros "Ho". by iApply "Hclose".
  Qed.

  Definition select_spec (choose : binding Σ args format_route) : iProp Σ :=
    (□ ∀ x a w, inputs (x,a) -∗ runtime w None -∗ run choose (x,a)
      (λ route, ⌜route = select_format profile x a w⌝ ∗ inputs (x,a) ∗ runtime w None))%I.

  Definition invalid_specification (bad : value) : iProp Σ :=
    (□ ∀ s w, ⌜payload (strings (codecs model)) w s = None⌝ -∗ hold s -∗ runtime w None -∗
      run_effect runtime bad s (reject (invalid_spec model s)) w (λ out _, hold s ∗ refs out))%I.

  Lemma bad_specifier x a w :
    select_format profile x a w = BadSpec ->
    exists s, a = Some s /\ payload (strings (codecs model)) w s = None.
  Proof.
    rewrite /select_format /empty_route. destruct a as [s|].
    - destruct (payload _ w s) as [[|c rest]|] eqn:Hpayload; last by intros _; exists s.
      all: destruct (exact_string (strings (codecs (defaults profile))) w x), (exact_integer (defaults profile) w x); discriminate.
    - destruct (exact_string (strings (codecs (defaults profile))) w x), (exact_integer (defaults profile) w x); discriminate.
  Qed.

  Definition format_binding (choose : binding Σ args format_route)
      (bad retain str : value) (source : binding Σ (option Id) Id)
      (checked : binding Σ actuals result) : binding Σ args result.
  Proof.
    refine {| run := λ a Φ, run choose a (λ route, match route with
      | BadSpec => run bad (spec_object profile a.2) Φ
      | KeepString => run retain a.1 Φ
      | IntegerString => run str a.1 Φ
      | InvokeFormat => run source a.2 (λ s, run checked (a.1,s) Φ)
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([]) "H";
      try by iApply (run_wand with "H Hk").
    iApply (run_wand with "H"). iIntros (s) "H". by iApply (run_wand with "H Hk").
  Defined.

  Definition format_operation (a : args) := format_call model a.1 a.2.

  Lemma implement_format choose bad retain str source checked :
    select_spec choose -∗ invalid_specification bad -∗
    rooted_operation runtime hold (λ x, succeed x) retain -∗
    rooted_operation runtime hold (λ x, render model Str (Some x)) str -∗
    loan_spec runtime argument hold source -∗
    loan_operation runtime supplied hold checked_format checked -∗
    loan_operation runtime inputs hold format_operation
      (format_binding choose bad retain str source checked).
  Proof.
    iIntros "#Hchoose #Hbad #Hretain #Hstr #Hsource #Hchecked !>" ([x a] w) "Ha Hw".
    iApply (run_wand choose with "(Hchoose Ha Hw)").
    iIntros (route) "(%Hroute & [Hx Ha] & Hw)".
    rewrite /run_effect /format_operation. cbn [fst snd].
    destruct route.
    - destruct (bad_specifier x a w (eq_sym Hroute)) as (s & -> & Hpayload).
      iApply (run_wand bad with "(Hbad [//] Ha Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "([Ha Ho] & Hw)". iExists after.
      iSplit; last by rewrite /pair_loan /=; iFrame.
      iPureIntro. by rewrite route_format -Hroute.
    - iApply (run_wand retain with "(Hretain Hx Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "([Hx Ho] & Hw)". iExists after.
      iSplit; last by rewrite /pair_loan /=; iFrame.
      iPureIntro. by rewrite route_format -Hroute.
    - iApply (run_wand str with "(Hstr Hx Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "([Hx Ho] & Hw)". iExists after.
      iSplit; last by rewrite /pair_loan /=; iFrame.
      iPureIntro. by rewrite route_format -Hroute.
    - iApply (run_wand source with "(Hsource [Ha] Hw)"); first by iFrame.
      iIntros (s) "(-> & Hs & Hclose & Hw)".
      iApply (run_wand checked with "(Hchecked [Hx Hs] Hw)"); first by iFrame.
      iIntros (out) "H". iDestruct "H" as (after Hstep) "([[Hx Hs] Ho] & Hw)".
      iDestruct ("Hclose" with "Hs") as "[_ Ha]". iExists after.
      iSplit; last by rewrite /pair_loan /=; iFrame.
      iPureIntro. by rewrite route_format -Hroute.
  Qed.

  Lemma publish_format {P V Handle} (receiver : P -> Id -> iProp Σ)
      (argument : P -> option Id -> iProp Σ)
      resolve decode denotes (owns : Handle -> Id -> iProp Σ)
      (publish : binding Σ result V) entry :
    loan_spec runtime receiver hold resolve -∗
    loan_spec runtime argument (accepted_ref hold) decode -∗
    publication_spec runtime hold denotes owns publish -∗
    loan_operation runtime inputs hold format_operation entry -∗
    Iris.Representation.format_spec model runtime receiver argument
      (owned_binding denotes owns
        (loan_binding (pair_binding resolve decode) (publish_binding entry publish))).
  Proof.
    iIntros "#Hleft #Hright #Hpub #Hentry".
    iPoseProof (loan_pair runtime receiver hold argument (accepted_ref hold)
      resolve decode with "Hleft Hright") as "#Hpair".
    iPoseProof (publish_loan runtime (pair_resources receiver argument) inputs hold
      (pair_binding resolve decode) denotes owns publish format_operation entry
      with "Hpair Hpub Hentry") as "#Hcall".
    iIntros "!>" (p q x a w _) "Hp Hq Hw".
    iApply ("Hcall" $! (p,q) (x,a) w with "[Hp Hq] Hw"). by iFrame.
  Qed.
End Rendering.
