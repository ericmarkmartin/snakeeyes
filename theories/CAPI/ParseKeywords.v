From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Indexed ParseArgs ParseKeywords.
From SnakeEyes.Iris Require Import Contract ParseArgs ParseKeywords.
From SnakeEyes.CAPI Require Import Reference PointerArray CString AsciiConversion ParseArgs.

Definition keyword_call {A} (args : A -> list loc -> list loc) (api : loc)
    (values : loc * loc * input * input * A * list loc) :=
  let '(h,k,f,ns,a,ps) := values in
  Call (Val api) (Val <$> (val_of_loc <$> (h :: k :: f.1 :: ns.1 :: args a ps))).

Section Keywords.
  Context `{!refinedcG Σ}.

  (* Empty names are non-null strings for positional-only parameters.
     The array terminator is a separate pointer after all names. *)
  Definition keyword_names (ns : input) (names : list text) :=
    (∃ ps, pointer_array ns.1 ns.2 (ps ++ [NULL_loc]) ∗
      [∗ list] ptr; s ∈ ps; names, cstring_fraction ptr ns.2 (flat_map utf8_char s))%I.

  Lemma wp_terminator ns names (Φ : val -> iProp Σ) :
    keyword_names ns names -∗ (keyword_names ns names -∗ Φ (val_of_loc NULL_loc)) -∗
    WP (use{PtrOp} (Val (ns.1 offset{void*}ₗ length names)))%E {{ Φ }}.
  Proof.
    iIntros "H HΦ". iDestruct "H" as (ps) "[Harray Hstrings]".
    iDestruct (big_sepL2_length with "Hstrings") as %Hlen. rewrite -Hlen.
    iApply (wp_pointer_array_read _ _ _ _ NULL_loc with "Harray").
    - by rewrite lookup_app_r // Nat.sub_diag.
    - iIntros "Harray". iApply "HΦ". iExists ps. by iFrame.
  Qed.

  Context {W O E : Type}.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable m : keyword_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition keyword_api n api :=
    keyword_spec m runtime (storage live address) (live_argument receiver)
      name keyword_names direct n (parse_entry (keyword_call supplied api)).
  Definition keyword_list_api project n api :=
    keyword_spec m runtime (storage live address) (live_argument receiver)
      name keyword_names (va_cursor project) n (parse_entry (keyword_call cursor_pointer api)).

  Lemma wp_sparse api h k f ns bytes t d x z w first mid last a b c :
    checked m (Pattern 1 2 0) bytes sparse_names w (Some d) ->
    contents (arrays (parser_ops m)) TuplePayload w t = Some [x] ->
    dictionary m w d = Some [(Some [122%Z],z)] ->
    keyword_api 3 api -∗ live_argument receiver h (Some t) -∗ live_argument receiver k (Some d) -∗
    name f bytes -∗ keyword_names ns sparse_names -∗ cells [first;mid;last] [a;b;c] -∗
    runtime w None -∗
    WP keyword_call supplied api (h,k,f,ns,tt,[first;mid;last]) {{ v,
      live_argument receiver h (Some t) ∗ live_argument receiver k (Some d) ∗
      name f bytes ∗ keyword_names ns sparse_names ∗
      cell first (val_of_loc (address w x)) ∗ cell mid b ∗
      ((⌜val_to_Z v i32 = Some 1 ∧ live w x ∧ live w z⌝ ∗
        cell last (val_of_loc (address w z)) ∗ runtime w None) ∨
       (⌜val_to_Z v i32 = Some 0⌝ ∗ cell last c ∗ ∃ e after,
        ⌜raise (parser_ops m) LookupFailure w e after⌝ ∗ runtime after (Some e))) }}.
  Proof.
    iIntros (Hok Ht Hd) "#Hapi Hh Hk Hf Hns Hp Hw".
    iPoseProof (run_sparse m runtime (storage live address) (live_argument receiver)
      name keyword_names direct (parse_entry (keyword_call supplied api))
      h k f ns tt [first;mid;last] [a;b;c] bytes t d x z w Hok eq_refl Ht Hd
      with "Hapi Hh Hk Hf Hns [] Hp Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "($ & $ & $ & $ & _ & H)".
    iDestruct "H" as (after Hresult) "[(_ & Hp & %Hlive) Hw]".
    destruct Hresult as [[-> ->]|[e [Herror [Hraise Hwords]]]].
    - simpl in Hlive. inversion Hlive as [|? ? [Hx _] Hrest]; subst.
      inversion Hrest as [|? ? [Hz _] _]; subst.
      iDestruct "Hp" as "($ & $ & Hlast & _)". iLeft. by iFrame.
    - rewrite Herror in Hv. rewrite Herror. destruct Hwords as [Hwords|Hwords];
        rewrite Hwords; iDestruct "Hp" as "($ & $ & Hlast & _)"; iRight; by iFrame.
  Qed.
End Keywords.
