From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Representation.
From SnakeEyes.CAPI Require Import CString Reference StatefulDecode.
From SnakeEyes.CPython Require Import UnicodeFromCode UnicodeCharCode UnicodeDecode
  CharAddress UnicodeEmpty CachedText CreatedText UTF8Frame UTF8Count UTF8Cache
  UTF8Allocation UTF8Full.

Local Open Scope Z_scope.

Definition built_count {O E} saved data (out : api_result O E) :=
  match out with
  | Returned _ => full_count saved (character_count data)
  | Raised _ => None
  end.

Section Build.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Definition built_input p data out saved w v :=
    (byte_buffer p data ∗ ∃ result after,
      ⌜build model data w result after⌝ ∗
      count_post out saved (built_count saved data result) ∗
      new_ref_result runtime owned result after v)%I.

  Lemma wp_utf8_hit_build e api rt p iv errors out saved data u w :
    val_to_Z iv i64 = Some (character_count data) -> utf8_hit rt data u ->
    fntbl_entry api (utf8_body e) -∗ hit_entry e rt data -∗
    loc_in_bounds rt (ly_size UnicodeCharCode.struct_runtime) -∗
    text_cache model runtime owned rt -∗ byte_buffer p data -∗ count_slot out saved -∗
    runtime w None -∗
    WP utf8_core api p iv errors out {{ built_input p data out saved w }}.
  Proof.
    iIntros (Hi Hhit) "Hfn Hget Hrt #Hcache Hp Hslot Hw".
    iPoseProof (wp_utf8_cached _ _ _ _ _ _ _ _ _ _ Hi Hhit
      with "Hfn Hget Hrt Hp Hslot") as "Hrun".
    iApply wp_fupd. iApply (wp_wand with "Hrun"). iIntros (v) "(%Heq & $ & Hout)".
    iMod ("Hcache" $! data u w with "[] Hw") as (x [Hnz Hbuild]) "[Hx Hw]".
    { iPureIntro. by apply utf8_hit_cached. }
    iModIntro. iExists (Returned x), w. iFrame "Hw Hout". iSplit; first done.
    iExists u. iFrame. iPureIntro. by rewrite Heq val_to_of_loc.
  Qed.

  (* The allocation service lends the input to the copy only after a
     successful allocation. Any extra scanner bounds may be provided
     for this particular input, without requiring all sources to fit. *)
  Definition ascii_allocation e p iv data w :=
    (runtime w None -∗ WP new_ascii e iv {{
      ascii_space (unavailable_text model runtime data w)
        (copy_full e p data (created_text model runtime owned data w)) }})%I.

  Definition ascii_support e rt p iv data w :=
    match data with
    | [] | [_] =>
      (hit_entry e rt data ∗ loc_in_bounds rt (ly_size UnicodeCharCode.struct_runtime) ∗
        text_cache model runtime owned rt)%I
    | _ => ascii_allocation e p iv data w
    end.

  Theorem wp_utf8_build e api rt p iv errors out saved data w :
    val_to_Z iv i64 = Some (character_count data) -> Forall ascii_range data ->
    fntbl_entry api (utf8_body e) -∗ ascii_support e rt p iv data w -∗
    byte_buffer p data -∗ count_slot out saved -∗ runtime w None -∗
    WP utf8_core api p iv errors out {{ built_input p data out saved w }}.
  Proof.
    iIntros (Hi Hbytes) "Hfn Huse Hp Hslot Hw". destruct data as [|a [|b tail]].
    - iDestruct "Huse" as "(Hget & Hrt & Hcache)".
      by iApply (wp_utf8_hit_build _ _ _ _ _ _ _ _ _ _ _ Hi (HitEmpty rt)
        with "Hfn Hget Hrt Hcache Hp Hslot Hw").
    - inversion Hbytes as [|? ? Ha ?]. iDestruct "Huse" as "(Hget & Hrt & Hcache)".
      by iApply (wp_utf8_hit_build _ _ _ _ _ _ _ _ _ _ _ Hi (HitOne rt a Ha)
        with "Hfn Hget Hrt Hcache Hp Hslot Hw").
    - iPoseProof (wp_utf8_many e api p iv errors out saved a b tail _ _ Hi
        with "Hfn Hp Hslot (Huse Hw)") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (v) "[$ H]".
      iDestruct "H" as "[(%Heq & Hslot & Hfail)|Hcreated]".
      + iDestruct "Hfail" as (err after Hmake) "Hw".
        iExists (Raised err), after. iFrame "Hw Hslot".
        iPureIntro. rewrite Heq. split; [by split|apply val_to_of_loc].
      + iDestruct "Hcreated" as (u [Heq _]) "[Hout Hcreated]".
        iDestruct "Hcreated" as (x after [Hnz Hbuild]) "[Hx Hw]".
        iExists (Returned x), after. iFrame "Hw Hout". iSplit; first done.
        iExists u. iFrame. iPureIntro. by rewrite Heq val_to_of_loc.
  Qed.
End Build.
