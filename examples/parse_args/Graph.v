From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Text Indexed TupleView
  ParseArgs GraphArguments ArgumentChoice ArgumentExample.
From SnakeEyes.Iris Require Import Contract ParseArgs.
From SnakeEyes.CAPI Require Import Binary Reference CString AsciiConversion
  ParseArgs ArgumentSlots ArgumentChoice.
From SnakeEyes.Examples.ParseArgs Require Import Code Proof.

Section Outcomes.
  Context `{!refinedcG Σ, Countable Id}.
  Variable system typ : Id.
  Variable address : object_heap Id -> Id -> loc.
  Variable runtime : object_heap Id -> option Id -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation model := (arguments system typ).
  Local Notation spec := (parse_api live address model runtime receiver TupleInput).
  Local Notation promote := (xnewref_spec runtime owned live address).
  Local Notation contract := (post address model runtime receiver owned).

  Definition exact allow q f bytes t w v :=
    (live_argument receiver q (Some t) ∗ name f bytes ∗
      ⌜match answer system typ allow t w with
       | Returned x => val_to_loc v = Some (address w x) | Raised _ => True end⌝ ∗
      new_ref_result runtime owned (answer system typ allow t w) w v)%I.

  Lemma specialize allow q f bytes t w v :
    contract allow q f bytes t w v -∗ exact allow q f bytes t w v.
  Proof.
    iIntros "($ & $ & H)". iDestruct "H" as (out after Hresult) "H".
    apply (choice_exact system typ allow t w) in Hresult as [-> ->]. done.
  Qed.

  Theorem wp_required client api keep q f bytes t w :
    matches (shape false) bytes ->
    fntbl_entry client (impl_client_hold keep api) -∗
    spec 1 api -∗ promote keep -∗
    live_argument receiver q (Some t) -∗ name f bytes -∗ runtime w None -∗
    WP call_pair client q f.1 {{ exact false q f bytes t w }}.
  Proof.
    iIntros (Hmatch) "Hfn Hapi Hkeep Hq Hname Hw".
    iPoseProof (wp_hold model live address runtime receiver owned client api keep q f bytes t w
      Hmatch with "Hfn Hapi Hkeep Hq Hname Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iEval (rewrite required_equiv) in "H". by iApply specialize.
  Qed.

  Theorem wp_default allow client api keep q f bytes t w :
    matches (shape allow) bytes -> q = address w t -> live w t ->
    fntbl_entry client (impl_client_optional_or_self keep api) -∗
    spec 1 api -∗ promote keep -∗
    live_argument receiver q (Some t) -∗ name f bytes -∗ runtime w None -∗
    WP call_pair client q f.1 {{ exact allow q f bytes t w }}.
  Proof.
    iIntros (Hmatch Hq Hlive) "Hfn Hapi Hkeep Hq Hname Hw".
    iPoseProof (wp_optional model live address runtime receiver owned allow client api keep
      q f bytes t w Hmatch Hq Hlive with "Hfn Hapi Hkeep Hq Hname Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". by iApply specialize.
  Qed.

  Corollary wp_omitted client api keep q f bytes t w :
    matches (shape true) bytes -> q = address w t -> live w t ->
    read_tuple w t = Some [] ->
    fntbl_entry client (impl_client_optional_or_self keep api) -∗
    spec 1 api -∗ promote keep -∗
    live_argument receiver q (Some t) -∗ name f bytes -∗ runtime w None -∗
    WP call_pair client q f.1 {{ v, live_argument receiver q (Some t) ∗ name f bytes ∗
      ⌜val_to_loc v = Some q⌝ ∗ owned q t ∗ runtime w None }}.
  Proof.
    iIntros (Hmatch Hq Hlive Hempty) "Hfn Hapi Hkeep Hq Hname Hw".
    iPoseProof (wp_default true client api keep q f bytes t w Hmatch Hq Hlive
      with "Hfn Hapi Hkeep Hq Hname Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iEval (rewrite /exact /answer /decision Hempty) in "H".
    iDestruct "H" as "($ & $ & %Hv & Href & $)".
    iDestruct "Href" as (p [Hp _]) "Hp".
    change (val_to_loc v = Some (address w t)) in Hv. rewrite -Hq in Hv.
    rewrite Hv in Hp.
    injection Hp as <-. by iFrame.
  Qed.

  (* The same raw-pointer result is obtained by passing the output
     addresses explicitly or via an active va_list. A shorter tuple
     preserves the unused word, including its uninitialized bits. *)
  Definition prefix q f bytes t w ps old xs v :=
    (⌜val_to_Z v i32 = Some 1⌝ ∗ live_argument receiver q (Some t) ∗ name f bytes ∗
     cells ps ((ArgumentSlots.encode (address w) <$> xs) ++ drop (length xs) old) ∗
     ⌜Forall (ready live address w) xs⌝ ∗ runtime w None)%I.

  Lemma wp_prefix {A} (via : A -> list loc -> list loc)
      (cursor : A -> list loc -> iProp Σ) client c
      p q f bytes t w ps old xs :
    valid TupleInput p bytes (Some t) -> arity p = 2%nat ->
    length ps = 2%nat -> length old = 2%nat ->
    (required p <= length xs <= 2)%nat -> read_tuple w t = Some xs ->
    parse_spec model runtime (storage live address) (live_argument receiver) name cursor
      TupleInput 2 (parse_entry (parse_call via client)) -∗
    live_argument receiver q (Some t) -∗ name f bytes -∗ cursor c ps -∗
    cells ps old -∗ runtime w None -∗
    WP parse_call via client (q,f,c,ps) {{ v, cursor c ps ∗ prefix q f bytes t w ps old xs v }}.
  Proof.
    iIntros (Hvalid Hn Hps Hold [Hmin Hmax] Hxs) "#Hparse Hx Hf Hc Hs Hw".
    iPoseProof ("Hparse" $! q f c ps old p bytes (Some t) w with "[] Hx Hf Hc Hs Hw") as "H";
      first done.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "(Hx & Hf & $ & H)".
    iDestruct "H" as (after Hstep) "[Hs Hw]".
    rewrite /ParseArgs.parse /ParseArgs.decide /ParseArgs.unpack Hn in Hstep.
    change (contents _ _ w t) with (read_tuple w t) in Hstep.
    rewrite Hxs (proj2 (Nat.leb_le _ _) Hmin) (proj2 (Nat.leb_le _ _) Hmax)
      complete_accepted in Hstep. destruct Hstep as [-> ->].
    iDestruct (retained_prefix live address w ps old xs with "Hs") as "[Hs %Hl]"; first lia.
    by iFrame.
  Qed.

  Theorem wp_pair client api p q f bytes t w d1 d2 o1 o2 xs :
    valid TupleInput p bytes (Some t) -> arity p = 2%nat ->
    (required p <= length xs <= 2)%nat -> read_tuple w t = Some xs ->
    fntbl_entry client (impl_client_pair api) -∗ spec 2 api -∗
    live_argument receiver q (Some t) -∗ name f bytes -∗
    cells [d1;d2] [o1;o2] -∗ runtime w None -∗
    WP Call (Val client) [Val q; Val f.1; Val d1; Val d2]
      {{ prefix q f bytes t w [d1;d2] [o1;o2] xs }}.
  Proof.
    iIntros (Hvalid Hn Hlen Hxs) "Hfn Hapi Hq Hf Hs Hw".
    iPoseProof (wp_pair_outputs model live address runtime receiver client api with
      "Hfn Hapi") as "Hclient".
    iPoseProof (wp_prefix supplied direct client tt p q f bytes t w [d1;d2] [o1;o2] xs
      Hvalid Hn eq_refl eq_refl Hlen Hxs with "Hclient Hq Hf [] Hs Hw") as "H"; first done.
    iApply (wp_wand with "H"). by iIntros (v) "[_ $]".
  Qed.

  Theorem wp_pair_v projection client api c p q f bytes t w d1 d2 o1 o2 xs :
    valid TupleInput p bytes (Some t) -> arity p = 2%nat ->
    (required p <= length xs <= 2)%nat -> read_tuple w t = Some xs ->
    fntbl_entry client (impl_client_tuple_v api) -∗
    list_api live address model runtime receiver projection 2 api -∗
    live_argument receiver q (Some t) -∗ name f bytes -∗
    va_cursor projection c [d1;d2] -∗ cells [d1;d2] [o1;o2] -∗ runtime w None -∗
    WP Call (Val client) [Val q; Val f.1; Val c] {{ v,
      va_cursor projection c [d1;d2] ∗ prefix q f bytes t w [d1;d2] [o1;o2] xs v }}.
  Proof.
    iIntros (Hvalid Hn Hlen Hxs) "Hfn Hapi".
    iPoseProof (wp_va model live address runtime receiver projection 2 client api
      with "Hfn Hapi") as "Hclient".
    by iApply (wp_prefix cursor_pointer (va_cursor projection) client c p q f bytes t w
      [d1;d2] [o1;o2] xs Hvalid Hn eq_refl eq_refl Hlen Hxs with "Hclient").
  Qed.

  Theorem wp_unpack_prefix client api q f bytes t w lo hi min max d1 d2 o1 o2 xs :
    count lo min -> count hi max -> (min <= length xs <= max)%nat ->
    (max <= 2)%nat -> read_tuple w t = Some xs ->
    fntbl_entry client (impl_client_unpack api) -∗
    unpack_api live address model runtime receiver 2 api -∗
    live_argument receiver q (Some t) -∗ optional_cstring_fraction f bytes -∗
    cells [d1;d2] [o1;o2] -∗ runtime w None -∗
    WP unpack_call client (q,f,lo,hi,[d1;d2]) {{ v,
      ⌜val_to_Z v i32 = Some 1⌝ ∗ live_argument receiver q (Some t) ∗
      optional_cstring_fraction f bytes ∗
      cells [d1;d2] ((ArgumentSlots.encode (address w) <$> xs) ++ drop (length xs) [o1;o2]) ∗
      ⌜Forall (ready live address w) xs⌝ ∗ runtime w None }}.
  Proof.
    iIntros (Hlo Hhi [Hmin Hmax] Hn Hxs) "Hfn Hapi Hq Hf Hs Hw".
    iPoseProof (wp_unpack model live address runtime receiver client api
      with "Hfn Hapi") as "#Hclient".
    iPoseProof ("Hclient" $! q f lo hi [d1;d2] [o1;o2] t bytes min max w
      with "[] Hq Hf Hs Hw") as "H".
    { iPureIntro. repeat split; try done; lia. }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "(Hq & Hf & H)".
    iDestruct "H" as (after Hstep) "[Hs Hw]".
    rewrite /unpack_tuple /ParseArgs.unpack in Hstep.
    change (contents _ _ w t) with (read_tuple w t) in Hstep.
    rewrite Hxs (proj2 (Nat.leb_le _ _) Hmin) (proj2 (Nat.leb_le _ _) Hmax)
      complete_accepted in Hstep. destruct Hstep as [-> ->].
    iDestruct (retained_prefix live address w [d1;d2] [o1;o2] xs with "Hs")
      as "[Hs %Hl]"; first by simpl; lia.
    by iFrame.
  Qed.
End Outcomes.
