From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Dispatch Number Integral Methods
  MethodIndex MethodArithmetic MethodNumber Text.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods MethodIndex MethodComparison
  MethodInvocation RootedOperation Publication Loan RootedSlot ObjectCall Number.
Require SnakeEyes.Iris.PreparedSlot SnakeEyes.Iris.Integral SnakeEyes.Iris.Warnings.
Require SnakeEyes.Runtime.Warnings.

Section Unary.
  Context {Σ : gFunctors} {W Slot S E : Type} `{Countable Id}.
  Variable profile : unary_profile W Id Slot S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation m := (unary_methods profile).
  Local Notation ints := (integers profile).
  Local Notation result := (api_result Id E).
  Local Notation value := (binding Σ Id result).
  Local Notation refs := (success_refs hold).
  Local Notation lookup := (number_lookup profile).

  (* The target protocol already accounts for binding, the implicit
     receiver argument and dropping the selected method on both exits. *)
  Lemma implement_python op invoke :
    invocation_spec runtime hold
      (invoke_or m (unary_name op) (λ y, reject (absent_method profile op y))) invoke -∗
    rooted_operation runtime hold (python_number profile op)
      (reindex_binding invoke (λ x, (x,[]))).
  Proof.
    iIntros "#Hinvoke !>" (x w) "Hx Hw".
    iPoseProof ("Hinvoke" $! x [] w with "Hx [] Hw") as "H"; first done.
    iApply (run_effect_wand with "H"). iIntros (out after _) "(Hx & _ & Ho)". by iFrame.
  Qed.

  Definition build_spec (build : binding Σ Z result) : iProp Σ :=
    (□ ∀ n w, runtime w None -∗
      run_effect runtime build n (construct ints MakeInt n) w (λ out _, refs out))%I.

  Lemma publish_integer {V Handle} denotes (owns : Handle -> Id -> iProp Σ)
      (publish : binding Σ result V) build :
    publication_spec runtime hold denotes owns publish -∗ build_spec build -∗
    Iris.Integral.construct_spec ints runtime (@eq Z) MakeInt
      (owned_binding denotes owns (publish_binding build publish)).
  Proof.
    iIntros "#Hpub #Hbuild !>" (i n w ->) "Hw".
    iApply (publish_run with "Hpub"). iApply (run_effect_wand with "(Hbuild Hw)").
    iIntros (out after _) "Ho". by iFrame.
  Qed.

  Definition integer_spec op (entry : value) : iProp Σ :=
    (□ ∀ x w n, ⌜integer_payload ints w x = Some n⌝ -∗ hold x -∗ runtime w None -∗
      run_effect runtime entry x (integer_action ints op x) w
        (λ out _, hold x ∗ refs out))%I.

  Definition integer_binding (op : unary_number) (read : binding Σ Id integer_view) (retain : value)
      (build : binding Σ Z result) : value.
  Proof.
    refine {| run := λ x Φ, run read x (λ seen, match seen with
      | NotInteger => False%I
      | ExactValue n => if keep_input op n then run retain x Φ else run build (integer_unary op n) Φ
      | SubclassValue n => run build (integer_unary op n) Φ
      end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand read with "H").
    iIntros ([|n|n]) "H"; first done.
    - destruct (keep_input op n); by iApply (run_wand with "H Hk").
    - by iApply (run_wand with "H Hk").
  Defined.

  Lemma implement_integer (protocol : index_protocol W Id E) op read retain build :
    numbers protocol = ints ->
    integer_view_spec runtime hold protocol read -∗
    rooted_operation runtime hold (λ x, succeed x) retain -∗ build_spec build -∗
    integer_spec op (integer_binding op read retain build).
  Proof.
    intros Hints. iIntros "#Hread #Hretain #Hbuild !>" (x w n Hn) "Hx Hw".
    iApply (run_wand read with "(Hread Hx Hw)"). iIntros (seen) "(%Hseen & Hx & Hw)".
    rewrite /observes_integer Hints Hn in Hseen.
    destruct seen as [|k|k]; first discriminate.
    - destruct Hseen as [Heq Hexact]. injection Heq as <-.
      destruct (keep_input op n) eqn:Hkeep.
      + iApply (run_wand retain with "(Hretain Hx Hw)"). iIntros (out) "H".
        iDestruct "H" as (after Hstep) "[Hrefs Hw]". iExists after. iFrame.
        iPureIntro. exists n. split; first done. by left.
      + iApply (run_wand build with "(Hbuild Hw)"). iIntros (out) "H".
        iDestruct "H" as (after Hstep) "[Ho Hw]". iExists after. iFrame.
        iPureIntro. by apply (proj2 (built_integer _ _ _ _ _ _ _ Hn (or_intror Hkeep))).
    - destruct Hseen as [Heq Hsub]. injection Heq as <-.
      iApply (run_wand build with "(Hbuild Hw)"). iIntros (out) "H".
      iDestruct "H" as (after Hstep) "[Ho Hw]". iExists after. iFrame.
      iPureIntro. by apply (proj2 (built_integer _ _ _ _ _ _ _ Hn (or_introl Hsub))).
  Qed.

  Definition warning_spec (warn : binding Σ unit (api_result unit E)) : iProp Σ :=
    (□ ∀ w, runtime w None -∗ run_effect runtime warn tt (warn_invert profile) w (λ _ _, emp))%I.

  (* A runtime can supply the 3.13 boolean inversion warning through
     its ordinary PyErr_WarnEx protocol, including warning-as-error. *)
  Lemma warning_from_api {P N V} (warnings : Runtime.Warnings.warning_model W Id E)
      (live : P -> option Id -> iProp Σ) (message : N -> text -> iProp Σ)
      (ssize : V -> Z -> Prop) category bytes p name one api :
    ssize one 1%Z ->
    (forall w, Runtime.Warnings.admissible warnings w (Some category)) ->
    (forall w out after, Runtime.Warnings.warn warnings (Some category) bytes 1 w out after ->
      warn_invert profile w out after) ->
    □ live p (Some category) -∗ □ message name bytes -∗
    Iris.Warnings.warn_spec warnings runtime live message ssize api -∗
    warning_spec (reindex_binding api (λ _ : unit, (p,name,one))).
  Proof.
    intros Hone Hadm Hrefine. iIntros "#Hp #Hmessage #Hapi !>" (w) "Hw".
    iPoseProof ("Hapi" $! p name one (Some category) bytes 1%Z w
      with "[] Hp Hmessage Hw") as "H".
    { iPureIntro. split; first done. split; [done|apply Hadm]. }
    iApply (run_wand api with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[_ Hw]". iExists after. iFrame.
    iPureIntro. by apply Hrefine.
  Qed.

  Definition boolean_binding (warn : binding Σ unit (api_result unit E)) (invert : value) : value :=
    dependent_binding (λ x, chain_binding (reindex_binding warn (λ _, tt))
      (reindex_binding invert (λ _ : unit, x))).

  Definition boolean_layout op :=
    forall w x, numeric_slot profile op w x = Some BooleanInvert ->
      op = Invert /\ forall mid, warn_invert profile w (Returned tt) mid ->
        exists n, integer_payload ints mid x = Some n /\ (n = 0%Z \/ n = 1%Z).

  Lemma implement_boolean op warn invert :
    boolean_layout op -> warning_spec warn -∗ integer_spec Invert invert -∗
    selected_loan runtime hold hold (lookup op) (Some (op,BooleanInvert))
      (invert_boolean profile) (boolean_binding warn invert).
  Proof.
    intros Hlayout. iIntros "#Hwarn #Hinvert !>" (x w Hroute) "Hx Hw".
    rewrite /number_lookup in Hroute.
    destruct (numeric_slot profile op w x) as [slot|] eqn:Hslot; last discriminate.
    injection Hroute as ->. destruct (Hlayout w x Hslot) as [Hop Hafter].
    iPoseProof (run_effect_frame _ _ _ _ _ _ (hold x) with "Hx (Hwarn Hw)") as "H".
    iApply (run_chain runtime (reindex_binding warn (λ _ : Id, tt))
      (reindex_binding invert (λ _ : unit, x)) x (warn_invert profile)
      (λ _, integer_action ints Invert x) w _ (λ out _, hold x ∗ refs out)%I with "H [] []").
    - by iIntros (e after _) "H".
    - iIntros ([] mid Hwarning) "[Hx _] Hw".
      destruct (Hafter mid Hwarning) as (n & Hn & _). by iApply ("Hinvert" with "[//] Hx Hw").
  Qed.

  Definition integer_layout op :=
    forall w x, numeric_slot profile op w x = Some IntegerNumber ->
      exists n, integer_payload ints w x = Some n.

  Definition native_spec op (native : S -> value) : iProp Σ :=
    (□ ∀ s, selected_loan runtime hold hold (lookup op) (Some (op,NativeNumber s))
      (native_number profile op s) (native s))%I.

  Definition handlers (python integer boolean : value) (native : S -> value)
      (choice : unary_number * unary_slot S) :=
    match choice.2 with
    | PythonNumber => python
    | IntegerNumber => integer
    | BooleanInvert => boolean
    | NativeNumber s => native s
    end.

  Lemma implement_number {P V Handle} op (receiver : P -> Id -> iProp Σ)
      resolve denotes (owns : Handle -> Id -> iProp Σ) (publish : binding Σ result V)
      read python integer boolean native absent :
    integer_layout op ->
    loan_spec runtime receiver hold resolve -∗ publication_spec runtime hold denotes owns publish -∗
    Iris.PreparedSlot.slot_read_spec runtime (logical_handle hold) (lookup op) read -∗
    rooted_operation runtime hold (python_number profile op) python -∗
    integer_spec op integer -∗
    selected_loan runtime hold hold (lookup op) (Some (op,BooleanInvert))
      (invert_boolean profile) boolean -∗
    native_spec op native -∗
    selected_loan runtime hold hold (lookup op) None (λ x, reject (unsupported profile op x)) absent -∗
    generic_number_spec runtime receiver lookup (unsupported profile) (number_handler profile) op
      (owned_binding denotes owns (loan_binding resolve (publish_binding
        (Iris.PreparedSlot.slot_binding read (handlers python integer boolean native) absent) publish))).
  Proof.
    intros Hlayout.
    iIntros "#Hloan #Hpub #Hread #Hpython #Hint #Hbool #Hnative #Habsent".
    iApply (publish_slot runtime hold hold (lookup op) (unsupported profile op)
      (number_handler profile) with "Hloan Hpub Hread [] Habsent").
    iIntros "!>" ([chosen selected]). iIntros "!>" (x w Hroute) "Hx Hw".
    pose proof Hroute as Hstored. rewrite /number_lookup in Hroute.
    destruct (numeric_slot profile op w x) as [slot|] eqn:Hslot; last discriminate.
    injection Hroute as <- <-. destruct slot as [| | |s].
    - by iApply ("Hpython" with "Hx Hw").
    - destruct (Hlayout w x Hslot) as (n & Hn). by iApply ("Hint" with "[//] Hx Hw").
    - by iApply ("Hbool" with "[//] Hx Hw").
    - by iApply ("Hnative" with "[//] Hx Hw").
  Qed.
End Unary.
