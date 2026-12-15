From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text AsciiConversion.
From SnakeEyes.Iris Require Import Contract AsciiConversion.
From SnakeEyes.CAPI Require Import Binary CString Binding.

Definition long_half := (2 ^ 63)%Z.
Definition result_type which := match which with SignedLong => i64 | UnsignedLong => u64 end.
Definition radix v base := val_to_Z v i32 = Some base.

Section AsciiConversion.
  Context `{!refinedcG Σ}.
  Local Notation input := (loc * Qp)%type.

  Definition name (p : input) s := cstring_fraction p.1 p.2 s.

  (* A bounded comparison may also read a prefix with no terminator.
     Zero length requires no access, including when a pointer is NULL. *)
  Definition readable (count : option Z) (p : input) (s : text) : iProp Σ :=
    match count with
    | None => name p s
    | Some n => name p s ∨ ⌜n = 0⌝ ∨
        ∃ bs, ⌜p.1.2 ≠ 0 ∧ byte_val <$> bs = s ∧ byte0 ∉ bs ∧ character_count s = n⌝ ∗
          p.1 ↦{p.2} ((λ b, MByte b None) <$> bs)
    end%I.

  Definition compare_api (api : loc) :=
    compare_spec readable None (caesium_binding
      (λ a : input * input, call_pair api a.1.1 a.2.1)
      (λ v result, val_to_Z v i32 = Some result)).

  Definition bounded_api (api : loc) : iProp Σ :=
    (□ ∀ size n, ⌜val_to_Z size ssize_t = Some n ∧ 0 <= n⌝ -∗
      compare_spec readable (Some n) (caesium_binding
        (λ a : input * input, Call (Val api) [Val a.1.1; Val a.2.1; Val size])
        (λ v result, val_to_Z v i32 = Some result)))%I.

  Definition slot (p : loc) : iProp Σ := (p ↦|void*|)%I.

  Definition written (p : loc) (src : input) (pos : nat) : iProp Σ :=
    (⌜has_layout_loc p void*⌝ ∗ p ↦ val_of_loc (src.1 +ₗ pos))%I.

  Definition entry which (api : loc) : binding Σ (input * option loc * val) Z :=
    caesium_binding (λ a : input * option loc * val,
      Call (Val api) [Val a.1.1.1; Val (default NULL_loc a.1.2); Val a.2])
      (λ v n, val_to_Z v (result_type which) = Some n).

  Definition parse_api {E : Type} (errno : E -> iProp Σ) (erange : E) which api :=
    parse_spec long_half name slot written radix errno erange which (entry which api).

  (* Reopen any byte at a legal end-pointer offset, including the NUL.
     Returning the byte restores the input string with its original share. *)
  Lemma name_byte p s pos :
    (pos <= length s)%nat ->
    name p s -∗ ∃ b, ⌜byte_val b = delimiter s pos⌝ ∗
      (p.1 +ₗ pos) ↦{p.2} [MByte b None] ∗
      ((p.1 +ₗ pos) ↦{p.2} [MByte b None] -∗ name p s).
  Proof.
    iIntros (Hpos) "H". iDestruct "H" as (bs [Hnz [Heq Hnul]]) "Hbs".
    have Hlen : length (List.firstn pos bs) = pos.
    { rewrite List.length_firstn. rewrite -Heq length_fmap in Hpos. lia. }
    have Hbyte : ∃ b rest, List.skipn pos bs ++ [byte0] = b :: rest ∧
      byte_val b = delimiter s pos.
    { rewrite -Heq /delimiter. change (∃ b rest, List.skipn pos bs ++ [byte0] = b :: rest ∧
        byte_val b = List.hd 0 (List.skipn pos (List.map byte_val bs))).
      rewrite List.skipn_map. destruct (List.skipn pos bs) as [|b rest].
      - exists byte0, []. done.
      - exists b, (rest ++ [byte0]). done. }
    destruct Hbyte as (b & rest & Hbyte & Hval).
    have Hsplit : bs ++ [byte0] = List.firstn pos bs ++ b :: rest.
    { rewrite -Hbyte app_assoc List.firstn_skipn. done. }
    rewrite Hsplit fmap_app heap_mapsto_app length_fmap Hlen fmap_cons heap_mapsto_cons.
    iDestruct "Hbs" as "(Hpre & Hb & Hpost)". iExists b. iFrame. iSplit; first done.
    iIntros "Hb". iExists bs. iSplit; first done.
    rewrite Hsplit fmap_app heap_mapsto_app length_fmap Hlen fmap_cons. iFrame "Hpre".
    iApply heap_mapsto_cons. by iFrame.
  Qed.
End AsciiConversion.
