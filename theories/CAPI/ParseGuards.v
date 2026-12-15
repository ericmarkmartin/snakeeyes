From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs Indexed Calls
  ParseArgs ParseUnits ParseSimple ParseGuards.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseSimple.
From SnakeEyes.CAPI Require Import Forward Reference AsciiConversion ParseArgs
  ParseUnits ParseProfile ParseSimple.

Definition output := (option loc * loc * val)%type.
Definition guard_args (d : output) :=
  match d.1.1 with Some cls => [cls;d.1.2] | None => [d.1.2] end.
Definition has_target (d : output) := present d.1.1.
Definition guard_shape flags (ds : list output) := (has_target <$> ds) = flags.

Fixpoint guard_width (flags : list bool) :=
  match flags with
  | [] => 0%nat
  | b::flags => ((if b then 2 else 1) + guard_width flags)%nat
  end.

Lemma tail_width ds flags :
  guard_shape flags ds -> length (flat_map guard_args ds) = guard_width flags.
Proof.
  intros <-. induction ds as [|[[[t|] p] old] ds IH]; first done;
    simpl; by rewrite IH.
Qed.

Section Guards.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : guard_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver type_ref owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition target (g : guard O) (p : option loc) : iProp Σ :=
    match g, p with
    | OfType cls, Some q => type_ref q cls
    | OfType _, None | _, Some _ => False%I
    | _, None => emp%I
    end.

  Definition guard_slot g (d : output) (s : cell_state (W * O)) :=
    (target g d.1.1 ∗
       match s with
       | Unchanged | Refused => cell d.1.2 d.2
       | Stored (w,x) => cell d.1.2 (val_of_loc (address w x)) ∗
           ⌜live w x ∧ (address w x).2 ≠ 0⌝
       | Disposed _ => False
       end)%I.

  Local Notation input := (λ h t, live_argument receiver h (Some t)).

  Definition guard_api flags :=
    profile_api guard_args (guard_shape flags) (guarded m) runtime input guard_slot (length flags).

  Lemma wp_forward_guards flags (names : list var_name) client api :
    guard_width flags = length names -> forwards (parser_params names) api ->
    fntbl_entry client (forwarder (parser_params names) api) -∗
    guard_api flags api -∗ guard_api flags client.
  Proof.
    iIntros (Hwidth Hargs) "Hfn Hapi".
    iApply (wp_profile with "Hfn Hapi"); last done.
    intros ds _ Hs. by rewrite (tail_width _ _ Hs).
  Qed.

  Lemma wp_partial api h f cls t x y cls_obj p q old prev fmt w :
    contents (arrays (arguments m)) TuplePayload w t = Some [x;y] ->
    matches_body [79;33;83] fmt ->
    subtype (calls m) w (actual_type (calls m) w x) cls_obj = true ->
    buffer (codecs m) Bytes w y = None ->
    guard_api [true;false] api -∗ input h t -∗ name f fmt -∗ type_ref cls cls_obj -∗
    cell p old -∗ cell q prev -∗ runtime w None -∗
    WP unit_call guard_args api (h,f,[(Some cls,p,old);(None,q,prev)]) {{ v,
      ⌜val_to_Z v i32 = Some 0⌝ ∗ input h t ∗ name f fmt ∗ type_ref cls cls_obj ∗
      cell p (val_of_loc (address w x)) ∗ cell q prev ∗ ∃ e after,
        ⌜mismatch m BuiltinBytes y w e after⌝ ∗ runtime after (Some e) }}.
  Proof.
    iIntros (Ht Hfmt Hcls Hy) "Hapi Ht Hf Hcls Hp Hq Hw".
    iPoseProof (wp_pair (arguments m) spelling (check m) runtime input guard_slot guard_args
      (guard_shape [true;false]) api h f (Some cls,p,old) (None,q,prev) t (OfType cls_obj)
      BuiltinBytes x y fmt w Ht Hfmt eq_refl with "Hapi Ht Hf [Hp Hcls] [Hq] Hw")
      as "H"; [iFrame|by iFrame|].
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r after [Hv Hsteps]) "[Hd Hw]".
    have Hreject : passes m BuiltinBytes w y = false by rewrite /passes Hy.
    destruct (late_rejection _ _ _ _ _ _ _ _ Hcls Hreject Hsteps) as (e & -> & He).
    iDestruct "Hd" as "[[Hcls [Hp _]] [[_ Hq] _]]". iFrame. done.
  Qed.

  Definition held h f cls t cls_obj x fmt w (v : val) :=
    (input h t ∗ name f fmt ∗ type_ref cls cls_obj ∗
      if subtype (calls m) w (actual_type (calls m) w x) cls_obj then
        ⌜val_to_loc v = Some (address w x)⌝ ∗ optional_ref owned (Some x) v ∗ runtime w None
      else ⌜val_to_loc v = Some NULL_loc⌝ ∗ ∃ e after,
        ⌜mismatch m (OfType cls_obj) x w e after⌝ ∗ runtime after (Some e))%I.

  Lemma wp_checked_calls api promote h f cls t cls_obj x fmt w dest :
    contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    matches_body [79;33] fmt ->
    guard_api [true] api -∗ xnewref_spec runtime owned live address promote -∗
    input h t -∗ name f fmt -∗ type_ref cls cls_obj -∗ dest ↦|void*| -∗ runtime w None -∗
    WP Call (Val api) [Val h; Val f.1; Val cls; Val dest] {{ v,
      (⌜val_to_Z v i32 = Some 0⌝ ∗ dest ↦|void*| ∗ held h f cls t cls_obj x fmt w (val_of_loc NULL_loc)) ∨
      (⌜val_to_Z v i32 = Some 1⌝ ∗ ⌜has_layout_loc dest void*⌝ ∗
        dest ↦ val_of_loc (address w x) ∗ WP Call (Val promote) [Val (address w x)]
        {{ held h f cls t cls_obj x fmt w }}) }}.
  Proof.
    iIntros (Ht Hfmt) "Hapi #Hkeep Ht Hfmt Hcls Hd Hw".
    iDestruct (output_space with "Hd") as (old) "[Hd _]".
    iPoseProof (wp_one (arguments m) spelling (check m) runtime input guard_slot guard_args
      (guard_shape [true]) api h f (Some cls,dest,old) t (OfType cls_obj) x fmt w Ht Hfmt eq_refl
      with "Hapi Ht Hfmt [Hcls Hd] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "(Ht & Hfmt & H)".
    iDestruct "H" as (out after [Hv Hstep]) "[[Hcls Hd] Hw]".
    rewrite /check /passes in Hstep. rewrite /held.
    destruct (subtype _ _ _ _) eqn:Hsub.
    - destruct Hstep as [-> ->].
      iDestruct "Hd" as "[[[%Ha _] Hd] %Hlive]".
      destruct Hlive as [Hx Hnz]. iRight. iFrame "Hd". do 2 (iSplit; first done).
      iPoseProof ("Hkeep" $! (val_of_loc (address w x)) (Some x) w None with "[] Hw") as "H".
      { iPureIntro. split; first done. split; [apply val_to_of_loc|done]. }
      iApply (wp_wand with "H"). iIntros (r) "(%Hr & Href & Hw)".
      rewrite val_to_of_loc in Hr. by iFrame.
    - destruct Hstep as (e & -> & He).
      iDestruct "Hd" as "[[%Ha %Hval] Hd]". iLeft. iSplit; first done.
      iSplitL "Hd"; first by iExists old; iFrame.
      iFrame "Ht Hfmt Hcls". iSplit; first by iPureIntro; apply val_to_of_loc.
      iExists e, after. by iFrame.
  Qed.
End Guards.
