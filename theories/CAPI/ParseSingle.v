From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseUnits ParseSchedule ParseSingle.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseSingle.
From SnakeEyes.CAPI Require Import Forward Reference AsciiConversion ParseArgs ParseUnits ParseProfile
  ParseChoice.

Section Single.
  Context `{!refinedcG Σ} {W O A Y E D K : Type}.
  Variable abi : projection D K.
  Variable m : unit_model W O A Y E.
  Variable permit : A -> O -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Local Notation input := (live_argument receiver).
  Local Notation called := (unit_call (spread abi)).
  Local Notation entry := (λ kinds, profile_entry (spread abi) (shape abi kinds)).

  Definition single_api kinds api :=
    single_spec m permit runtime input slot name (length kinds) (entry kinds api).

  Lemma wp_forward_single kinds (names : list var_name) client api :
    arity abi kinds = length names -> forwards (parser_params names) api ->
    fntbl_entry client (forwarder (parser_params names) api) -∗
    single_api kinds api -∗ single_api kinds client.
  Proof.
    intros Hlen Hcall.
    refine (wp_forward_action (spread abi) (shape abi kinds) runtime slot input
      (parse m) (admitted m permit (length kinds)) names client api _ Hcall).
    intros w t n us ds bytes Hok Hshape. by rewrite (argument_count _ _ _ Hshape).
  Qed.

  Lemma wp_convert k api h f d a x bytes w :
    classify abi d = k -> matches_body (spelling m a) bytes -> permit a x w ->
    single_api [k] api -∗ input h (Some x) -∗ name f bytes -∗
    slot a d Unchanged -∗ runtime w None -∗
    WP called api (h,f,[d]) {{ v,
      input h (Some x) ∗ name f bytes ∗ ∃ out after,
      ⌜val_to_Z v i32 = Some (encode_result (λ _, 1) 0 out).1 ∧ advance m a x w out after⌝ ∗
      slot a d (initial (step_of out)) ∗ runtime after (unit_error out) }}.
  Proof.
    iIntros (Hk Hfmt Hp) "Hapi Hh Hf Hd Hw".
    have Hshape : shape abi [k] [d] by subst k.
    iPoseProof (run_one m permit runtime input slot name (entry [k] api) h f d a x bytes w
      Hfmt Hp with "Hapi Hh Hf Hd Hw") as "H".
    iApply (wp_wand with "(H [//])"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "($ & $ & H)". iDestruct "H" as (out after [-> Hout]) "[Hd Hw]".
    iExists out, after. iFrame. by destruct out as [[y b]|[written e]].
  Qed.

  Lemma wp_invalid kinds api h f ds arg n us bytes why w :
    profile m (length kinds) n us ds bytes -> shape abi kinds ds ->
    plan n (length us) arg = rejected why ->
    single_api kinds api -∗ input h arg -∗ name f bytes -∗ fresh slot us ds -∗
    runtime w None -∗ WP called api (h,f,ds) {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
      input h arg ∗ name f bytes ∗ fresh slot us ds ∗
      ∃ e after, ⌜raise (arguments m) why w e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Hprofile Hshape Hwhy) "#Hapi Hh Hf Hd Hw".
    have Hok : admitted m permit (length kinds) w arg n us ds bytes.
    { split; first done. rewrite /safe Hwhy /schedule_safe. by destruct us. }
    iPoseProof ("Hapi" $! h f ds arg us n bytes w with "[//] Hh Hf Hd Hw [//]") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (r Hv) "(Hh & Hf & H)".
    iDestruct "H" as (after Hrun) "[Hd Hw]".
    apply (invalid m n us arg w why r after Hwhy) in Hrun as (e & Hraise & ->).
    iFrame "Hh Hf Hd". iSplit; first done. iExists e,after. by iFrame.
  Qed.
End Single.
