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
Section Profile.
  Context `{!refinedcG Σ} {D Y E : Type}.
  Variable spread : D -> list loc.
  Variable shape : list D -> Prop.

  Definition profile_entry (api : loc) : binding Σ (loc * input * list D) (answer Y E).
  Proof.
    refine {| run := λ a Φ, (⌜shape a.2⌝ -∗ run (unit_entry spread api) a Φ)%I |}.
    iIntros (a Φ Ψ) "H Hk %Hs". by iApply (run_wand with "(H [//]) Hk").
  Defined.

  Context {W O A : Type}.
  Variable m : unit_model W O A Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.

  Definition profile_api n api :=
    tuple_spec m runtime receiver slot name n (profile_entry api).

  Lemma wp_single api h f d t a x bytes w :
    contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    matches_body (spelling m a) bytes -> shape [d] ->
    profile_api 1 api -∗ receiver h t -∗ name f bytes -∗ slot a d Unchanged -∗ runtime w None -∗
    WP unit_call spread api (h,f,[d]) {{ v,
      receiver h t ∗ name f bytes ∗ ∃ out after,
      ⌜val_to_Z v i32 = Some (encode_result (λ _, 1) 0 out).1 ∧ advance m a x w out after⌝ ∗
      slot a d (initial (step_of out)) ∗ runtime after (unit_error out) }}.
  Proof.
    iIntros (Hx Hfmt Hshape) "Hapi Hh Hf Hd Hw".
    iPoseProof (run_single m runtime receiver slot name (profile_entry api)
      h f d t a x bytes w Hx Hfmt with "Hapi Hh Hf Hd Hw") as "H".
    iApply (wp_wand with "(H [//])"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "($ & $ & H)". iDestruct "H" as (out after [-> Hout]) "[Hd Hw]".
    iExists out, after. iFrame. by destruct out as [[y b]|[written e]].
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
    iIntros (Ht Hfmt Hshape) "#Hapi Hh Hf Hd1 Hd2 Hw".
    iPoseProof ("Hapi" $! h f [d1;d2] t [a;b] 2%nat bytes w
      with "[] Hh Hf [Hd1 Hd2] Hw") as "H".
    { iPureIntro. rewrite /profile /valid /body /= !app_nil_r.
      repeat split; try done. change (2 <= 8)%nat. lia. }
    { rewrite /fresh /=. by iFrame. }
    iApply (wp_wand with "(H [//])"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "($ & $ & H)".
    iDestruct "H" as (after Hparse) "[Hd Hw]".
    iExists r, after. iFrame. iPureIntro. split; first done.
    by apply (exact_count m [a;b] t [x;y] w r after Ht eq_refl).
  Qed.

  Lemma wp_profile n (names : list var_name) client api :
    (forall ds, length ds = n -> shape ds -> length (flat_map spread ds) = length names) ->
    forwards (parser_params names) api ->
    fntbl_entry client (forwarder (parser_params names) api) -∗
    profile_api n api -∗ profile_api n client.
  Proof.
    iIntros (Hcount Hforward) "#Hfn #Hapi !>". iIntros (h f ds t us minimum fmt w Hok) "Hh Hf Hd Hw %Hs".
    iPoseProof ("Hapi" $! h f ds t us minimum fmt w with "[//] Hh Hf Hd Hw [//]") as "H".
    iApply (wp_forward (parser_params names) client api
      (val_of_loc <$> (h :: f.1 :: flat_map spread ds)) with "Hfn H"); first done.
    apply pointers_typed. simpl. by rewrite (Hcount ds (proj2 (proj2 Hok)) Hs).
  Qed.
End Profile.
