From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Integer Number HashInteger.
From SnakeEyes.CAPI Require Import Exception Integer.
From SnakeEyes.CPython Require Import Probe HashSlotFrame HashFallback HashCondition HashCast
  HashFinish LongFrame LongDispatch LongError LongHashFrame LongHashFinish LongHashClients.

(* Share the digit helpers with the PyLong_AsSsize_t implementation. *)
Definition conversion_hash_env conversion signed word := {|
  lh_compact_value := long_compact_value conversion;
  lh_count := long_count conversion;
  lh_compact := long_compact conversion;
  lh_sign := long_sign conversion;
  lh_signed := signed;
  lh_word := word
|}.

Section Recovery.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : hash_validation W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable env : hash_symbols.
  Local Notation payload := (hash_payload model).

  (* These assumptions only describe objects and fields. Neither
     prescribes the result of the indirect call after PyErr_Clear. *)
  Definition retained_integer : iProp Σ :=
    (□ ∀ r obj n w why e mid after, ⌜payload w obj = Some n⌝ -∗
      ⌜as_ssize (max_int ssize_t) (Some n) = Raised why⌝ -∗
      ⌜cast_failure model why w e mid⌝ -∗ ⌜clear_cast model e mid after⌝ -∗
      owned r obj -∗ runtime after None -∗ ⌜payload after obj = Some n⌝)%I.

  Definition static_integer_slot target : iProp Σ :=
    (□ ∀ w, runtime w None -∗ integer_hash_word env target ∗
      (integer_hash_word env target -∗ runtime w None))%I.

  Theorem long_hash_recovery hash target :
    long_hash_code hash target -∗ long_access payload runtime owned -∗
    retained_integer -∗ static_integer_slot target -∗
    cast_recovery domain64 model runtime owned env.
  Proof.
    iIntros "#Hcode #Haccess #Hretained #Hslot !>" (r obj n w why e mid after Hn Hover He Hclear)
      "Hr Hw".
    iAssert (⌜payload after obj = Some n⌝)%I as %Hafter.
    { by iApply ("Hretained" $! r obj n w why e mid after with "[] [] [] [] Hr Hw"). }
    iSplit; first done.
    iDestruct ("Hslot" with "Hw") as "[Hfield Hclose]".
    iExists target. iFrame "Hfield". iIntros "Hfield".
    by iApply (wp_long_hash_payload _ _ _ _ _ _ _ _ _ Hafter with "Hcode Haccess Hr (Hclose Hfield)").
  Qed.

  Lemma long_hash_result_access :
    long_access payload runtime owned -∗ hash_result_access model runtime owned.
  Proof.
    iIntros "#Haccess !>" (p x w) "Hp Hw".
    iDestruct ("Haccess" $! p x w) as "[#Hbit _]".
    by iApply ("Hbit" with "[$Hp $Hw]").
  Qed.

  Variable class : W -> E -> loc.

  Theorem long_hash_conversion hash target :
    long_hash_code hash target -∗ long_access payload runtime owned -∗
    retained_integer -∗ static_integer_slot target -∗
    as_ssize_spec payload (cast_failure model) runtime owned (hs_as_ssize env) -∗
    occurred_spec runtime class (hs_occurred env) -∗ indicator_safe runtime class -∗
    clear_spec runtime (clear_cast model) (hs_clear env) -∗
    hash_result_access model runtime owned ∗ hash_cast_entries domain64 model runtime owned class env.
  Proof.
    iIntros "Hcode #Haccess Hretained Hslot Hcast Hprobe Hsafe Hclear".
    iSplit; first by iApply (long_hash_result_access with "Haccess").
    iFrame "Hcast Hprobe Hsafe Hclear".
    by iApply (long_hash_recovery with "Hcode Haccess Hretained Hslot").
  Qed.
End Recovery.

Lemma long_hash_shared_code `{!refinedcG Σ} conversion signed word target :
  let hash := conversion_hash_env conversion signed word in
  long_entries conversion -∗ fntbl_entry (fn_loc target) (long_hash_body hash WordViews) -∗
  lh_views hash WordViews -∗ long_hash_code hash target.
Proof.
  iIntros (hash) "(_ & _ & Hcompact & Hvalue & Hcount & Hsign) Hfn Hviews".
  by iFrame.
Qed.
