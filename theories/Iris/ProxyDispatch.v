From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Dictionary Lookup ProxyLookup RequiredItem.
From SnakeEyes.Iris Require Import Contract Effects Argument Loan ItemCalls FilteredLookup
  ExceptionFilter StorageRead Realization RealizeEffects RealizePublication RealizeLookup
  ProxyLookup RequiredItem.

(* Read the route and backing object before handing control to a getter.
   A whole-runtime implementation can use its own storage to read the
   backing object. Its delegated call needs no separate caller root for
   that object. The original two roots remain independently owned. *)
Section Dispatch.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable tables : dict_model W O E.
  Variable miss : O -> O -> W -> E -> W -> Prop.
  Variable exact : W -> O -> bool.
  Variable other : lookup_model W O E.
  Variable target : W -> O -> option O.
  Local Notation inner := (items tables miss exact other).
  Local Notation model := (forwarded target inner).
  Local Notation args := (O * O)%type.
  Local Notation result := (api_result O E).
  Variable runtime : W -> option E -> iProp Σ.
  Variable unicode : W -> O -> Prop.
  Variable hold : O -> iProp Σ.
  Variable probe : binding Σ args (api_result (option O) E).
  Variable missing fallback : binding Σ args result.
  Variable clear : binding Σ E unit.
  Local Notation borrow := (pair_loan hold hold).
  Local Notation choice := (probe_spec probe tables exact runtime no_loan hold hold).
  Local Notation construct := (item_call_spec runtime no_loan hold hold
    (λ x k, reject (miss x k)) missing).
  Local Notation ordinary := (item_call_spec runtime no_loan hold hold (get other Item) fallback).

  Definition selector (check : W -> O -> bool) : binding Σ args bool :=
    storage_read runtime (λ w a, Some (check w a.1)).
  Definition resolve := storage_read runtime (λ w x, Some (source target w x)).
  Definition classify : binding Σ E bool := reindex_binding identity_binding (is_missing other Item).
  Definition getter := relay resolve
    (dispatch probe missing (selector exact) fallback).
  Definition optional := lookup_binding (selector (direct exact target)) probe getter classify clear.

  Lemma choose left check :
    ⊢ item_choice_spec runtime left hold (λ x _ w, check w x) (selector check).
  Proof.
    iIntros "!>" (x k w) "Hx Hk Hw". iExists w,None,(check w x). iFrame.
    iSplit; first done. iIntros "Hw". by iFrame.
  Qed.

  Lemma backing : ⊢ capture resolve target runtime hold no_loan.
  Proof.
    iIntros "!>" (x w) "Hx Hw". iExists w,None,(source target w x). iFrame.
    iSplit; first done. iIntros "Hw". iFrame. iSplit; first done. by iIntros "_".
  Qed.

  Lemma outer_probe : choice -∗ probe_spec probe tables exact runtime hold hold hold.
  Proof.
    iIntros "#H !>" (x k w Hexact) "Hx Hk Hw".
    iApply (run_effect_wand with "(H [//] [] Hk Hw)"); first done.
    iIntros (r after _) "(_ & Hk & Hr)". by iFrame.
  Qed.

  Lemma get_ok :
    choice -∗ construct -∗ ordinary -∗
    strong_get_spec model Item runtime unicode borrow hold getter.
  Proof.
    iIntros "#Hprobe #Hmissing #Hslot". rewrite item_get_exact.
    iApply (forward_item resolve _ target inner runtime hold no_loan hold hold with "[] []").
    - iApply backing.
    - iApply (implement_dispatch probe missing _ fallback tables miss exact other
        runtime no_loan hold hold with "[] Hprobe Hmissing Hslot"). iApply choose.
  Qed.

  Lemma optional_ok :
    choice -∗ construct -∗ ordinary -∗
    exception_clear_spec runtime (is_missing other Item) (clear_missing other) clear -∗
    strong_lookup_spec model Item runtime unicode borrow hold optional.
  Proof.
    iIntros "#Hprobe #Hmissing #Hslot #Hclear".
    iApply (implement_optional model Item runtime unicode borrow hold
      (selector (direct exact target)) probe getter classify clear with "[] [] [] [] Hclear").
    - iApply (implement_route _ tables miss exact other runtime hold hold unicode target with "[]").
      iApply choose.
    - iApply (implement_direct probe tables miss exact other runtime hold hold hold unicode
        target with "[]"). by iApply (outer_probe with "Hprobe").
    - by iApply (get_ok with "Hprobe Hmissing Hslot").
    - iIntros "!>" (e w) "Hw". by iFrame.
  Qed.

  Lemma realize_getter :
    realizable probe -> realizable missing -> realizable fallback -> realizable getter.
  Proof.
    intros. apply realize_relay; first apply realize_storage_read.
    by apply realize_dispatch; try apply realize_storage_read.
  Qed.

  Lemma realize_optional_lookup :
    realizable probe -> realizable missing -> realizable fallback ->
    realizable clear -> realizable optional.
  Proof.
    intros. apply realize_lookup; try done.
    - apply realize_storage_read.
    - by apply realize_getter.
    - apply realize_reindex. apply realize_identity.
  Qed.
End Dispatch.
