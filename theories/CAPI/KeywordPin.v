From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text ParseArgs ParseKeywords ArgumentSlots
  KeywordCode KeywordFlow.
From SnakeEyes.Iris Require Import Contract KeywordAPI KeywordFlow.
From SnakeEyes.CAPI Require Import Reference AsciiConversion ParseArgs ParseKeywords
  OutputCall KeywordFlow.

Section Choice.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable view : W -> O -> option O -> list O -> nat -> Prop.
  Variable m : O -> option O -> operations W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable address : W -> O -> loc.
  Variable live : W -> O -> Prop.
  Variable receiver owned : loc -> O -> iProp Σ.

  (* The obligation concerns just the selected word on success. A
     comparison that raises may already have invalidated that word. *)
  Definition usable i (r : record W O E) after :=
    status r = Returned tt ->
    exists saved x, writes r !! i = Some (Some (saved,x)) /\ live after x /\
      address saved x = address after x /\ (address after x).2 <> 0.

  Definition selected i (r : record W O E) (after : W) (v : val) :=
    (match status r with
     | Raised e => ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime after (Some e)
     | Returned _ => ∃ saved x, ⌜writes r !! i = Some (Some (saved,x)) ∧
         val_to_loc v = Some (address after x)⌝ ∗
         optional_ref owned (Some x) v ∗ runtime after None
     end)%I.

  Definition post h k f ns ps old bytes names t kw i (action : W -> record W O E -> W -> Prop)
      w v :=
    (live_argument receiver h (Some t) ∗ live_argument receiver k kw ∗
      name f bytes ∗ keyword_names ns names ∗
      ∃ r after, ⌜action w r after⌝ ∗ cells ps (patch (word address) old (writes r)) ∗
        selected i r after v)%I.

  Lemma wp_select api promote h k f ns ps old p bytes names t kw w xs count i slot :
    let action := K.run (m t kw) (compile p names xs count) in
    valid view (length ps) w p bytes names t kw xs count ->
    ps !! i = Some slot ->
    (forall r after, action w r after -> usable i r after) ->
    dynamic_api view m runtime address receiver (length ps) api -∗
    xnewref_spec runtime owned live address promote -∗
    live_argument receiver h (Some t) -∗ live_argument receiver k kw -∗
    name f bytes -∗ keyword_names ns names -∗ cells ps old -∗ runtime w None -∗
    WP keyword_call supplied api (h,k,f,ns,tt,ps) {{ branch slot promote
      (post h k f ns ps old bytes names t kw i action w) }}.
  Proof.
    iIntros (action Hvalid Hslot Hsafe) "#Hapi #Hretain Ht Hk Hf Hns Hp Hw".
    iPoseProof (wp_dynamic view m runtime address receiver supplied direct _ api h k f ns tt
      ps old p bytes names t kw w xs count Hvalid eq_refl with "Hapi Ht Hk Hf Hns [] Hp Hw")
      as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "(Ht & Hk & Hf & Hns & _ & H)".
    iDestruct "H" as (r after [Hrun Hv]) "[Hw Hp]".
    destruct (status r) as [[]|e] eqn:Hstatus.
    - iRight. iSplit; first done.
      destruct (Hsafe r after Hrun Hstatus) as (saved & x & Hwrite & Hlive & Haddr & Hnz).
      have Hlen : (length (writes r) <= length ps)%nat.
      { destruct Hvalid as (_ & [Hnames _] & _ & Harity & _).
        rewrite -Harity -Hnames. eapply caller_bound; exact Hrun. }
      iApply (wp_current address live r ps old i slot saved x after _
        Hslot Hlen Hwrite Hlive Haddr Hnz with "Hp").
      iIntros (value Hcur) "Hp". iPoseProof ("Hretain" $! value (Some x) after None with "[] Hw") as "Hcall"; first done.
      iApply (wp_wand with "Hcall").
      iIntros (returned) "(%Heq & Href & Hw)".
      iFrame "Ht Hk Hf Hns". iExists r,after. iFrame "Hp". iSplit; first done.
      rewrite /selected Hstatus. iExists saved,x. iFrame.
      iPureIntro. split; first done. by rewrite Heq; destruct Hcur as [_ [? _]].
    - iLeft. iSplit; first done. iFrame "Ht Hk Hf Hns". iExists r,after. iFrame "Hp".
      iSplit; first done. rewrite /selected Hstatus. iFrame. iPureIntro. apply val_to_of_loc.
  Qed.
End Choice.
