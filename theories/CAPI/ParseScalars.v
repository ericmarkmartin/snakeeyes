From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Truth Text Indexed IndexedInteger
  ParseArgs ParseUnits ParseSimple ParseScalars.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseSimple ParseStore.
From SnakeEyes.CAPI Require Import Forward Reference AsciiConversion ParseArgs
  ParseUnits ParseProfile ParseSimple.

(* The native prototype distinguishes equal-width types. The machine
   predicate interprets c as the raw byte at the char destination. *)
Inductive scalar_pointer :=
  | CharOut | UCharOut | ShortOut | UShortOut | IntOut | UIntOut
  | SizeOut | LongOut | ULongOut | LongLongOut | ULongLongOut.

Definition storage a :=
  match a with
  | ByteChecked | ByteMask => UCharOut
  | ShortChecked => ShortOut | ShortMask => UShortOut
  | IntChecked | Predicate | CodePoint => IntOut | IntMask => UIntOut
  | LongChecked => LongOut | LongMask => ULongOut
  | WideChecked => LongLongOut | WideMask => ULongLongOut
  | SignedSize => SizeOut | Octet => CharOut
  end.

Definition machine ty :=
  match ty with
  | CharOut | UCharOut => u8 | ShortOut => i16 | UShortOut => u16
  | IntOut => i32 | UIntOut => u32 | SizeOut => ssize_t
  | LongOut | LongLongOut => i64 | ULongOut | ULongLongOut => u64
  end.

Definition output := (scalar * loc * val)%type.
Definition kind (d : output) := d.1.1.
Definition scalar_args (d : output) := [d.1.2].
Definition signature tys (ds : list output) := (λ d, storage (kind d)) <$> ds = tys.

Lemma tail_width ds : length (flat_map scalar_args ds) = length ds.
Proof. induction ds; [done|simpl; congruence]. Qed.

Section Scalars.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : scalar_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition saved it p (v : val) :=
    (⌜has_layout_loc p (it_layout it) ∧ has_layout_val v (it_layout it)⌝ ∗ p ↦ v)%I.
  Definition stored it p n :=
    (⌜has_layout_loc p (it_layout it)⌝ ∗ ∃ v, ⌜val_to_Z v it = Some n⌝ ∗ p ↦ v)%I.

  Definition original (d : output) := saved (machine (storage (kind d))) d.1.2 d.2.
  Definition initialized (d : output) := stored (machine (storage (kind d))) d.1.2.
  Definition scalar_slot := destination kind original initialized.

  Local Notation input := (λ h t, live_argument receiver h (Some t)).

  Definition scalar_api tys :=
    profile_api scalar_args (signature tys) (scalars m) runtime input scalar_slot (length tys).

  Lemma wp_forward_scalars tys (names : list var_name) client api :
    length tys = length names -> forwards (parser_params names) api ->
    fntbl_entry client (forwarder (parser_params names) api) -∗
    scalar_api tys api -∗ scalar_api tys client.
  Proof.
    iIntros (Hwidth Hargs) "Hfn Hapi".
    iApply (wp_profile with "Hfn Hapi"); last done.
    intros ds Hlen _. by rewrite tail_width Hlen.
  Qed.

  Definition scalar_post h f t a x fmt w v :=
    (input h t ∗ name f fmt ∗ ∃ out after, ⌜convert m a x w out after ∧
      val_to_Z v i32 = Some (encode_result id (-1) out).1⌝ ∗ runtime after (pending out))%I.

  Lemma wp_scalar_call api h f t a x fmt w p :
    storage a = IntOut ->
    contents (arrays (arguments m)) TuplePayload w t = Some [x] ->
    matches_body (spelling a) fmt ->
    scalar_api [IntOut] api -∗ input h t -∗ name f fmt -∗
    p ↦|it_layout i32| -∗ runtime w None -∗
    WP Call (Val api) [Val h; Val f.1; Val p] {{ v,
      (⌜val_to_Z v i32 = Some 0⌝ ∗ p ↦|it_layout i32| ∗
        scalar_post h f t a x fmt w (i2v (-1) i32)) ∨
      (⌜val_to_Z v i32 = Some 1⌝ ∗ ⌜has_layout_loc p (it_layout i32)⌝ ∗
        ∃ n z, ⌜val_to_Z z i32 = Some n⌝ ∗ p ↦ z ∗ scalar_post h f t a x fmt w z) }}.
  Proof.
    iIntros (Hty Ht Hfmt) "Hapi Ht Hfmt Hp Hw".
    iDestruct "Hp" as (prev Hprev Hp) "Hp".
    have Hsig : signature [IntOut] [(a,p,prev)] by rewrite /signature /= Hty.
    iPoseProof (wp_one (arguments m) spelling (convert m) runtime input scalar_slot scalar_args
      (signature [IntOut]) api h f (a,p,prev) t a x fmt w Ht Hfmt Hsig
      with "Hapi Ht Hfmt [Hp] Hw") as "H".
    { rewrite /scalar_slot /destination /original /kind /= Hty. by iFrame. }
    iApply (wp_wand with "H"). iIntros (v) "(Ht & Hfmt & H)".
    iDestruct "H" as (out after [Hv Hstep]) "[[_ Hd] Hw]".
    destruct out as [n|e].
    - iEval (rewrite /initialized /kind /= Hty) in "Hd".
      iDestruct "Hd" as "[%Hl Hd]". iDestruct "Hd" as (z Hz) "Hp".
      iRight. do 2 (iSplit; first done). iExists n, z. iFrame "Hp Ht Hfmt".
      iSplit; first done. iExists (Returned n), after. by iFrame.
    - iEval (rewrite /original /kind /= Hty) in "Hd".
      iDestruct "Hd" as "[%Hprev' Hp]". iLeft. iSplit; first done.
      iSplitL "Hp"; first by iExists prev; iFrame.
      iFrame "Ht Hfmt". iExists (Raised e), after. by iFrame.
  Qed.

  Definition size_destination q old (result : api_result Z E) :=
    match result with
    | Returned n => stored ssize_t q n
    | Raised _ => saved ssize_t q old
    end.

  Lemma wp_truth_size api h f t x y fmt w b mid p q prev old :
    contents (arrays (arguments m)) TuplePayload w t = Some [x;y] ->
    matches_body [112;110] fmt ->
    (forall r after, truth m x w r after -> r = Returned b /\ after = mid) ->
    scalar_api [IntOut;SizeOut] api -∗ input h t -∗ name f fmt -∗
    saved i32 p prev -∗ saved ssize_t q old -∗ runtime w None -∗
    WP unit_call scalar_args api (h,f,[(Predicate,p,prev);(SignedSize,q,old)]) {{ v,
      input h t ∗ name f fmt ∗ stored i32 p (truth_int IsTrue b) ∗ ∃ result after,
        ⌜indexed_size (integers m) y mid result after ∧
          val_to_Z v i32 = Some (encode_result (λ _, 1) 0 result).1⌝ ∗
        size_destination q old result ∗ runtime after (pending result) }}.
  Proof.
    iIntros (Ht Hfmt Htruth) "Hapi Ht Hfmt Hp Hq Hw".
    iPoseProof (wp_pair (arguments m) spelling (convert m) runtime input scalar_slot scalar_args
      (signature [IntOut;SizeOut]) api h f (Predicate,p,prev) (SignedSize,q,old) t
      Predicate SignedSize x y fmt w Ht Hfmt eq_refl with "Hapi Ht Hfmt [Hp] [Hq] Hw")
      as "H"; [by iFrame|by iFrame|].
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (r after [Hv Hcollect]) "[Hd Hw]".
    apply truth_size in Hcollect as [(e & Ht' & _)|(b' & ready & out & Ht' & Hread & ->)].
    { destruct (Htruth _ _ Ht') as [Hbad _]. discriminate. }
    destruct (Htruth _ _ Ht') as [[= ->] ->].
    destruct out as [n|e]; iDestruct "Hd" as "[[_ Hp] [[_ Hq] _]]"; iFrame "Hp".
    - iExists (Returned n), after. by iFrame.
    - iExists (Raised e), after. by iFrame.
  Qed.
End Scalars.
