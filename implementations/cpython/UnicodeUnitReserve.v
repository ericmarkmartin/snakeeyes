From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import GCHeader GCTrackFrame NoMemoryGuard ReserveState
  InitReserve CharWrite CachedText UnicodeUnit UnicodeData UnicodeNewFrame UnicodeNewStorage
  UnicodeASCIIReserve WideCharacterReserve UnicodeUnitFrame UnicodeUnitApi.

Section Reserve.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable model : text_model W O E.
  Variable inner : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.

  Definition uu_loans new rt :=
    (text_cache model inner owned rt ∗
      wide_budget token oom gc d t interp cls mt model inner owned new ∗
      (∀ c, uk_budget model inner owned token oom gc d t interp cls mt new c))%I.

  (* A singleton above Latin-1 calls unicode_char. Its allocator
     takes the actual character as maximum, while longer strings
     pass the limit of the storage class selected by the scanner. *)
  Theorem uu_reserved e ch links new h N rt tbl :
    runtime_global h = reserve_runtime d ->
    new_services token new h (uu_new e) N rt tbl -∗
    new_services token new h (ch_new ch) N rt tbl -∗
    recovery_entries oom gc d (nu_nomemory new) -∗
    data_entries (ch_data ch) links (CompactData false) -∗
    uu_loans new rt -∗ uu_services token model inner owned e ch new rt.
  Proof.
    iIntros (Hrt) "#Hnew #Hone #Hrecover #Hdata (#Hcache & #Hwide & #Hbudget)".
    iFrame "Hcache". iSplit.
    - by iApply (wide_character_reserved token oom gc d t interp cls mt model inner owned
        ch links new h N rt tbl Hrt
        with "Hone Hrecover Hdata Hwide").
    - iIntros (c). by iApply (uk_reserve_credit model inner owned token oom gc d t interp cls mt
        new h (uu_new e) N rt tbl c Hrt
        with "Hnew Hrecover Hbudget").
  Qed.
End Reserve.
