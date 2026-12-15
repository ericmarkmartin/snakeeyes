From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs ParseUnits.
From SnakeEyes.Iris Require Import Contract ParseUnits.
From SnakeEyes.CAPI Require Import Forward AsciiConversion ParseArgs ParseUnits.
Local Open Scope string_scope.
Local Open Scope list_scope.

Definition pointer_params names : list parameter := (λ x, (x,PtrOp)) <$> names.
Definition parser_params tail := pointer_params ("args"::"fmt"::tail).

Lemma pointers_typed (ps : list loc) names :
  length ps = length names ->
  Forall2 well_typed (val_of_loc <$> ps) (pointer_params names).
Proof.
  revert names. induction ps as [|p ps IH]; intros [|x xs] H; try done.
  constructor; [apply pointer_arg|]. apply IH. by injection H.
Qed.

(* A projected variadic entry covers only its checked extra types.
   In particular, O! consumes a type and a destination while S, Y
   and U each consume one destination. The shape predicate is a
   precondition of the concrete binding, independent of format validity. *)
Definition checked_entry {Σ : gFunctors} {H D R : Type} (shape : list D -> Prop)
    (entry : binding Σ (H * list D) R) : binding Σ (H * list D) R.
Proof.
  refine {| run := λ a Φ, (⌜shape a.2⌝ -∗ run entry a Φ)%I |}.
  iIntros (a Φ Ψ) "H Hk %Hs". by iApply (run_wand with "(H [//]) Hk").
Defined.

Section Profile.
  Context `{!refinedcG Σ} {D Y E : Type}.
  Variable spread : D -> list loc.
  Variable shape : list D -> Prop.

  Definition profile_entry (api : loc) : binding Σ (loc * input * list D) (answer Y E) :=
    checked_entry shape (unit_entry spread api).

  Context {W O A : Type}.
  Variable m : unit_model W O A Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.

  Definition profile_api n api :=
    tuple_spec m runtime receiver slot name n (profile_entry api).

  Definition action_api {X} (input : loc -> X -> iProp Σ) action admit api :=
    positional_spec_for runtime slot name input action admit (profile_entry api).

  Definition profile_for admit := action_api receiver (parse m) admit.

  Local Notation condition := (W -> O -> nat -> list A -> list D -> text -> Prop)%type.

  Lemma wp_single_for (admit : condition) api h f d t a x bytes w :
    contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    admit w t 1%nat [a] [d] bytes -> shape [d] ->
    profile_for admit api -∗ receiver h t -∗ name f bytes -∗ slot a d Unchanged -∗ runtime w None -∗
    WP unit_call spread api (h,f,[d]) {{ v,
      receiver h t ∗ name f bytes ∗ ∃ out after,
      ⌜val_to_Z v i32 = Some (encode_result (λ _, 1) 0 out).1 ∧ advance m a x w out after⌝ ∗
      slot a d (initial (step_of out)) ∗ runtime after (unit_error out) }}.
  Proof.
    iIntros (Hx Hfmt Hshape) "Hapi Hh Hf Hd Hw".
    iPoseProof (run_single_for m runtime receiver slot name admit (profile_entry api)
      h f d t a x bytes w Hx Hfmt with "Hapi Hh Hf Hd Hw") as "H".
    iApply (wp_wand with "(H [//])"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "($ & $ & H)". iDestruct "H" as (out after [-> Hout]) "[Hd Hw]".
    iExists out, after. iFrame. by destruct out as [[y b]|[written e]].
  Qed.

  Lemma wp_single api h f d t a x bytes w :
    contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    matches_body (spelling m a) bytes -> shape [d] ->
    profile_api 1 api -∗ receiver h t -∗ name f bytes -∗ slot a d Unchanged -∗ runtime w None -∗
    WP unit_call spread api (h,f,[d]) {{ v,
      receiver h t ∗ name f bytes ∗ ∃ out after,
      ⌜val_to_Z v i32 = Some (encode_result (λ _, 1) 0 out).1 ∧ advance m a x w out after⌝ ∗
      slot a d (initial (step_of out)) ∗ runtime after (unit_error out) }}.
  Proof.
    intros Hx Hfmt Hshape. apply (wp_single_for (λ _ _, profile m 1) api h f d t a x bytes w Hx);
      last done.
    rewrite /profile /valid /body /= !app_nil_r.
    repeat split; try done. change (1 <= 8)%nat. lia.
  Qed.

  Lemma wp_exact_for (admit : condition) api h f ds t us xs bytes w :
    contents (arrays (arguments m)) TuplePayload w t = Some xs ->
    length xs = length us -> admit w t (length us) us ds bytes -> shape ds ->
    profile_for admit api -∗ receiver h t -∗ name f bytes -∗
    fresh slot us ds -∗ runtime w None -∗
    WP unit_call spread api (h,f,ds) {{ v,
      receiver h t ∗ name f bytes ∗ ∃ r after,
      ⌜val_to_Z v i32 = Some (encode_result (λ _, 1) 0 (outcome r)).1 ∧
        convert_all m us xs w r after⌝ ∗
      slots slot us ds (outputs r) ∗ runtime after (pending (outcome r)) }}.
  Proof.
    iIntros (Ht Hlen Hfmt Hshape) "#Hapi Hh Hf Hd Hw".
    iPoseProof ("Hapi" $! h f ds t us (length us) bytes w with "[//] Hh Hf Hd Hw") as "H".
    iApply (wp_wand with "(H [//])"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "($ & $ & H)".
    iDestruct "H" as (after Hparse) "[Hd Hw]".
    iExists r,after. iFrame. iPureIntro. split; first done.
    by apply (exact_count m us t xs w r after Ht Hlen).
  Qed.

  Lemma wp_two_for (admit : condition) api h f d1 d2 t a b x y bytes w :
    contents (arrays (arguments m)) TuplePayload w t = Some [x;y] ->
    admit w t 2%nat [a;b] [d1;d2] bytes -> shape [d1;d2] ->
    profile_for admit api -∗ receiver h t -∗ name f bytes -∗
    slot a d1 Unchanged -∗ slot b d2 Unchanged -∗ runtime w None -∗
    WP unit_call spread api (h,f,[d1;d2]) {{ v,
      receiver h t ∗ name f bytes ∗ ∃ r after,
      ⌜val_to_Z v i32 = Some (encode_result (λ _, 1) 0 (outcome r)).1 ∧
        convert_all m [a;b] [x;y] w r after⌝ ∗
      slots slot [a;b] [d1;d2] (outputs r) ∗ runtime after (pending (outcome r)) }}.
  Proof.
    iIntros (Ht Hfmt Hshape) "#Hapi Hh Hf Hd1 Hd2 Hw".
    iApply (wp_exact_for admit api h f [d1;d2] t [a;b] [x;y] bytes w Ht eq_refl Hfmt Hshape
      with "Hapi Hh Hf [Hd1 Hd2] Hw").
    rewrite /fresh /=. by iFrame.
  Qed.

  Lemma wp_two api h f d1 d2 t a b x y bytes w :
    contents (arrays (arguments m)) TuplePayload w t = Some [x;y] ->
    matches_body (spelling m a ++ spelling m b) bytes -> shape [d1;d2] ->
    profile_api 2 api -∗ receiver h t -∗ name f bytes -∗
    slot a d1 Unchanged -∗ slot b d2 Unchanged -∗ runtime w None -∗
    WP unit_call spread api (h,f,[d1;d2]) {{ v,
      receiver h t ∗ name f bytes ∗ ∃ r after,
      ⌜val_to_Z v i32 = Some (encode_result (λ _, 1) 0 (outcome r)).1 ∧
        convert_all m [a;b] [x;y] w r after⌝ ∗
      slots slot [a;b] [d1;d2] (outputs r) ∗ runtime after (pending (outcome r)) }}.
  Proof.
    intros Ht Hfmt Hshape. apply (wp_two_for (λ _ _, profile m 2) api h f d1 d2 t a b x y bytes w Ht);
      last done.
    rewrite /profile /valid /body /= !app_nil_r.
    repeat split; try done. change (2 <= 8)%nat. lia.
  Qed.

  Lemma wp_forward_action {X : Type} (input : loc -> X -> iProp Σ) action
      (admit : W -> X -> nat -> list A -> list D -> text -> Prop)
      (names : list var_name) client api :
    (forall w t n us ds bytes, admit w t n us ds bytes -> shape ds -> length (flat_map spread ds) = length names) ->
    forwards (parser_params names) api ->
    fntbl_entry client (forwarder (parser_params names) api) -∗
    action_api input action admit api -∗ action_api input action admit client.
  Proof.
    iIntros (Hcount Hforward) "#Hfn #Hapi !>". iIntros (h f ds t us minimum fmt w Hok) "Hh Hf Hd Hw %Hs".
    iPoseProof ("Hapi" $! h f ds t us minimum fmt w with "[//] Hh Hf Hd Hw [//]") as "H".
    iApply (wp_forward (parser_params names) client api
      (val_of_loc <$> (h :: f.1 :: flat_map spread ds)) with "Hfn H"); first done.
    apply pointers_typed. simpl. by rewrite (Hcount w t minimum us ds fmt Hok Hs).
  Qed.

  Lemma wp_forward_profile (admit : condition) (names : list var_name) client api :
    (forall w t n us ds bytes, admit w t n us ds bytes -> shape ds -> length (flat_map spread ds) = length names) ->
    forwards (parser_params names) api ->
    fntbl_entry client (forwarder (parser_params names) api) -∗
    profile_for admit api -∗ profile_for admit client.
  Proof. apply wp_forward_action. Qed.

  Lemma wp_profile n (names : list var_name) client api :
    (forall ds, length ds = n -> shape ds -> length (flat_map spread ds) = length names) ->
    forwards (parser_params names) api ->
    fntbl_entry client (forwarder (parser_params names) api) -∗
    profile_api n api -∗ profile_api n client.
  Proof.
    intros Hcount. apply (wp_forward_profile (λ _ _, profile m n)).
    intros w t k us ds bytes Hok Hs. exact (Hcount ds (proj2 (proj2 Hok)) Hs).
  Qed.
End Profile.
