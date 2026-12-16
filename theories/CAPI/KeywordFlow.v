From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text ParseArgs ArgumentSlots KeywordCode KeywordFlow.
From SnakeEyes.Iris Require Import Contract KeywordAPI KeywordFlow.
From SnakeEyes.CAPI Require Import Binding Reference AsciiConversion ParseArgs ParseKeywords.

Section Dynamic.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable view : W -> O -> option O -> list O -> nat -> Prop.
  Variable m : O -> option O -> operations W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable address : W -> O -> loc.
  Variable receiver : loc -> O -> iProp Σ.

  Definition word (saved : W * O) := val_of_loc (address saved.1 saved.2).
  Definition code_result v (answer : api_result unit E) :=
    val_to_Z v i32 = Some (encode_result (λ _,1%Z) 0%Z answer).1.

  Definition api_spec {A} (args : A -> list loc -> list loc)
      (cursor : A -> list loc -> iProp Σ) n api :=
    dynamic_spec view m runtime cell word (live_argument receiver) name keyword_names cursor n
      (caesium_binding (keyword_call args api) code_result).

  (* PyArg_ParseTupleAndKeywords and PyArg_VaParseTupleAndKeywords.
     The captured world for each written word can be different. *)
  Definition dynamic_api n api := api_spec supplied direct n api.
  Definition dynamic_list_api project n api :=
    api_spec cursor_pointer (va_cursor project) n api.

  Lemma wp_dynamic {A} args (cursor : A -> list loc -> iProp Σ)
      n api h k f ns a ps old p bytes names t kw w xs count :
    valid view n w p bytes names t kw xs count -> length ps = n ->
    api_spec args cursor n api -∗ live_argument receiver h (Some t) -∗
    live_argument receiver k kw -∗ name f bytes -∗ keyword_names ns names -∗
    cursor a ps -∗ cells ps old -∗ runtime w None -∗
    WP keyword_call args api (h,k,f,ns,a,ps) {{ v,
      live_argument receiver h (Some t) ∗ live_argument receiver k kw ∗
      name f bytes ∗ keyword_names ns names ∗ cursor a ps ∗
      ∃ r after, ⌜K.run (m t kw) (compile p names xs count) w r after ∧
          code_result v (status r)⌝ ∗ runtime after (pending_error (status r)) ∗
        cells ps (patch word old (writes r)) }}.
  Proof.
    iIntros (Hvalid Hlen) "#Hapi Ht Hk Hf Hnames Ha Hp Hw".
    iPoseProof ("Hapi" $! h k f ns a ps old p bytes names t kw w xs count
      with "[] [Ht Hk Hf Hnames Ha] Hp Hw") as "H"; [done|by iFrame|].
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (answer Hv) "[($ & $ & $ & $ & $) H]".
    iDestruct "H" as (r after [Hstep <-]) "[Hw Hp]". iExists r,after. by iFrame.
  Qed.

  (* A caller can promote a selected output once the identity is still
     live and the address has not moved. Other words may be stale. *)
  Lemma wp_current (live : W -> O -> Prop) (r : record W O E) ps old
      i (slot : loc) saved obj after (Φ : val -> iProp Σ) :
    ps !! i = Some slot -> (length (writes r) <= length ps)%nat ->
    writes r !! i = Some (Some (saved,obj)) ->
    live after obj -> address saved obj = address after obj -> (address after obj).2 <> 0 ->
    cells ps (patch word old (writes r)) -∗
    (∀ v, ⌜borrowed live address after (Some obj) v⌝ -∗
      cells ps (patch word old (writes r)) -∗ Φ v) -∗
    WP (use{PtrOp} (Val slot))%E {{ Φ }}.
  Proof.
    iIntros (Hp Hlen Hw Hlive Haddr Hnz) "Hps Hk".
    iDestruct (big_sepL2_length with "Hps") as %Hsize. rewrite patch_length in Hsize.
    have Hvalue := patch_received word old (writes r) i (saved,obj) ltac:(by rewrite -Hsize) Hw.
    iDestruct (big_sepL2_lookup_acc _ _ _ _ _ _ Hp Hvalue with "Hps") as "[[%Hly Hslot] Hback]".
    destruct Hly as [Hptr Hword]. iEval (rewrite /word /= Haddr) in "Hslot".
    iApply (wp_deref with "Hslot"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hslot". rewrite mem_cast_id_loc.
    iApply "Hk"; first by iPureIntro; rewrite /borrowed val_to_of_loc.
    iApply "Hback". iSplit; first done. by rewrite /word /= Haddr.
  Qed.
End Dynamic.
