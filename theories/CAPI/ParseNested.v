From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseUnits ParseGrouping ParseNested.
From SnakeEyes.Iris Require Import Contract Argument ParseUnits ParseNested.
From SnakeEyes.CAPI Require Import Forward Reference AsciiConversion ParseArgs ParseUnits ParseProfile
  ParseChoice.
Local Open Scope list_scope.

Section Nested.
  Context `{!refinedcG Σ} {W O A Y E D K : Type}.
  Variable abi : projection D K.
  Variable m : unit_model W O A Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable action : fields A -> O -> W -> answer Y E -> W -> Prop.
  Local Notation arg := (λ h t, live_argument receiver h (Some t)).
  Local Notation called := (unit_call (spread abi)).
  Local Notation units := (translate (@fst A D)).
  Local Notation dests := (translate (@snd A D)).

  (* A nested sequence changes the input traversal. The C variadic
     arguments are still a flat, left-to-right stream of destinations. *)
  Definition group_api kinds api :=
    nested_spec m runtime arg name slot action (length kinds)
      (reindex_binding (profile_entry (spread abi) (shape abi kinds) api)
        (λ a, (a.1,leaves a.2))).

  Lemma wp_forward_group kinds (names : list var_name) client api :
    arity abi kinds = length names -> forwards (parser_params names) api ->
    fntbl_entry client (forwarder (parser_params names) api) -∗
    group_api kinds api -∗ group_api kinds client.
  Proof.
    iIntros (Hlen Hcall) "#Hfn #Hapi !>". iIntros (h f fs x fmt w Hok) "Hh Hf Hd Hw %Hs".
    iPoseProof ("Hapi" $! h f fs x fmt w with "[//] Hh Hf Hd Hw [//]") as "H".
    iApply (wp_forward (parser_params names) client api
      (val_of_loc <$> (h :: f.1 :: flat_map (spread abi) (leaves (dests fs)))) with "Hfn H");
      first done.
    apply pointers_typed. simpl. by rewrite (argument_count _ _ _ Hs) Hlen.
  Qed.

  Lemma wp_group kinds api h f fs x bytes w :
    valid m (units fs) bytes -> shape abi kinds (leaves (dests fs)) ->
    group_api kinds api -∗ arg h x -∗ name f bytes -∗
    fresh slot (leaves (units fs)) (leaves (dests fs)) -∗ runtime w None -∗
    WP called api (h,f,leaves (dests fs)) {{ v,
      arg h x ∗ name f bytes ∗ ∃ r after,
        ⌜val_to_Z v i32 = Some (encode_result (λ _,1) 0 (outcome r)).1 ∧
          action (units fs) x w r after⌝ ∗ slots slot (leaves (units fs))
          (leaves (dests fs)) (outputs r) ∗ runtime after (pending (outcome r)) }}.
  Proof.
    iIntros (Hfmt Hshape) "#Hapi Hh Hf Hd Hw".
    have Hlen : length (leaves (units fs)) = length kinds.
    { rewrite /shape in Hshape. rewrite -Hshape.
      by rewrite length_fmap !leaf_count. }
    iPoseProof ("Hapi" $! h f fs x bytes w with "[] Hh Hf Hd Hw [//]") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "($ & $ & H)".
    iDestruct "H" as (after Hparse) "[Hd Hw]". iExists r,after. by iFrame.
  Qed.
End Nested.
