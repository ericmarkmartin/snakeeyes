From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed BufferAccess
  ParseArgs ParseUnits ParseStrings.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseStrings.
From SnakeEyes.CAPI Require Import Forward Reference AsciiConversion ParseArgs
  ParseUnits ParseProfile.
Require SnakeEyes.CAPI.Ssize.

Inductive qualifier := TextPtr | BytePtr.
Definition pointer_kind a :=
  match accepts a with Binary => BytePtr | _ => TextPtr end.
Definition signature a := (pointer_kind a,counted a).

Record output := Output {
  requested : format;
  pointer : loc;
  previous : val;
  length_cell : option (loc * val)
}.

Definition actual d := (pointer_kind (requested d),present (length_cell d)).
Definition shape tys (ds : list output) := (actual <$> ds) = tys.
Definition spread d :=
  match length_cell d with Some (q,_) => [pointer d;q] | None => [pointer d] end.
Definition width (tys : list (qualifier * bool)) :=
  (length tys + length (filter (λ a, a.2 = true) tys))%nat.

Lemma arguments_width tys ds : shape tys ds -> length (flat_map spread ds) = width tys.
Proof.
  intros <-. rewrite /width. induction ds as [|[a p old [[q n]|]] ds IH]; first done;
    cbn [flat_map spread length_cell pointer app]; rewrite fmap_cons filter_cons;
    case_decide as H; try done; simpl; simpl in IH; lia.
Qed.

Section Strings.
  Context `{!refinedcG Σ} {W O B K T E : Type}.
  Variable m : string_model W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable address : B -> loc.

  (* Recording the historical pointer does not give permission to
     dereference it after a callback or the release of a view. *)
  Definition pointer_value old (writeback : option (write B)) :=
    match writeback with
    | None => old
    | Some (None,_) => val_of_loc NULL_loc
    | Some (Some p,_) => val_of_loc (address p)
    end.

  Definition length_value {A} (writeback : option (write A)) :=
    match writeback with None => None | Some y => y.2 end.

  Definition cells d (writeback : option (write B)) :=
    (cell (pointer d) (pointer_value (previous d) writeback) ∗
     match length_cell d with
     | None => emp
     | Some (q,old) => Ssize.output q old (length_value writeback)
     end)%I.

  Definition slot a d (state : cell_state (write B)) :=
    (⌜a = requested d ∧ counted a = present (length_cell d)⌝ ∗
      match state with
      | Unchanged | Refused => cells d None
      | Stored y => cells d (Some y)
      | Disposed _ => False
      end)%I.

  Local Notation input := (λ h t, live_argument receiver h (Some t)).
  Local Notation model := (borrowed_strings m).

  Definition string_api tys :=
    profile_for spread (shape tys) model runtime input slot (admitted m (length tys)).

  Lemma wp_forward_strings tys (names : list var_name) client api :
    width tys = length names -> forwards (parser_params names) api ->
    fntbl_entry client (forwarder (parser_params names) api) -∗
    string_api tys api -∗ string_api tys client.
  Proof.
    iIntros (Hwidth Hargs) "Hfn Hapi".
    iApply (wp_forward_profile with "Hfn Hapi"); last done.
    intros w t n us ds bytes _ Hs. by rewrite (arguments_width _ _ Hs).
  Qed.

  Lemma wp_string api h f d t x bytes w :
    Indexed.contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    matches_body (spelling (requested d)) bytes ->
    counted (requested d) = present (length_cell d) -> permitted m (requested d) x w ->
    string_api [actual d] api -∗ input h t -∗ name f bytes -∗ cells d None -∗ runtime w None -∗
    WP unit_call spread api (h,f,[d]) {{ v, input h t ∗ name f bytes ∗ ∃ r after,
      ⌜val_to_Z v i32 = Some (encode_result (λ _, 1) 0 r).1 ∧
        convert m (requested d) x w r after⌝ ∗
      cells d (writes r) ∗ runtime after (unit_error r) }}.
  Proof.
    iIntros (Ht Hfmt Hcount Hsafe) "Hapi Ht Hf Hd Hw".
    have Hadmit : admitted m 1 w t 1 [requested d] [d] bytes.
    { split; last by eapply single_safe; eassumption.
      rewrite /profile /valid /body /= !app_nil_r.
      repeat split; try done. change (1 <= 8)%nat. lia. }
    iPoseProof (wp_single_for spread (shape [actual d]) model runtime input slot (admitted m 1)
      api h f d t (requested d) x bytes w Ht Hadmit eq_refl
      with "Hapi Ht Hf [Hd] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r after Hstep) "[[_ Hd] Hw]".
    iExists r, after. iSplit; first done. destruct r as [[y b]|[[y|] e]]; by iFrame.
  Qed.

  Definition counted_post h f a p prev t x fmt w v :=
    (input h t ∗ name f fmt ∗ ∃ r after, ⌜convert m a x w r after ∧
      val_to_Z v ssize_t = Some (measured r)⌝ ∗
      cell p (pointer_value prev (writes r)) ∗ runtime after (unit_error r))%I.

  Lemma wp_counted_call api h f a p prev t x fmt w q :
    counted a = true -> Indexed.contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    matches_body (spelling a) fmt ->
    string_api [(pointer_kind a,true)] api -∗ input h t -∗ name f fmt -∗
    cell p prev -∗ q ↦|it_layout ssize_t| -∗ runtime w None -∗
    WP Call (Val api) [Val h; Val f.1; Val p; Val q] {{ v,
      (⌜val_to_Z v i32 = Some 0⌝ ∗ q ↦|it_layout ssize_t| ∗
         counted_post h f a p prev t x fmt w (i2v (-1) ssize_t)) ∨
      (⌜val_to_Z v i32 = Some 1⌝ ∗ ⌜has_layout_loc q (it_layout ssize_t)⌝ ∗
         ∃ n z, ⌜val_to_Z z ssize_t = Some n⌝ ∗ q ↦ z ∗ counted_post h f a p prev t x fmt w z) }}.
  Proof.
    iIntros (Hcount Ht Hfmt) "Hapi Ht Hf Hp Hq Hw".
    iDestruct "Hq" as (old Hold Hq) "Hq".
    have Hsafe : permitted m a x w by destruct a as [kind []]; try done; destruct kind; done.
    iPoseProof (wp_string api h f (Output a p prev (Some (q,old))) t x fmt w Ht Hfmt Hcount Hsafe
      with "Hapi Ht Hf [Hp Hq] Hw") as "H".
    { rewrite /cells /=. by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "(Ht & Hf & H)".
    iDestruct "H" as (r after [Hv Hconv]) "[[Hp Hq] Hw]".
    destruct (counted_response m a x w r after Hcount Hconv) as [dest n|e|e].
    - iDestruct "Hq" as (z [_ Hz]) "Hq".
      iRight. do 2 (iSplit; first done). iExists n,z. iFrame "Hq".
      iSplit; first done. iFrame "Ht Hf".
      iExists (complete (dest,Some n)), after. by iFrame.
    - iLeft. iSplit; first done.
      iSplitL "Hq"; first by iApply Ssize.output_layout.
      iFrame "Ht Hf". iExists (stop None e), after. by iFrame.
    - iLeft. iSplit; first done.
      iSplitL "Hq"; first by iApply Ssize.output_layout.
      iFrame "Ht Hf". iExists (stop (Some cleared) e), after. by iFrame.
  Qed.
End Strings.
