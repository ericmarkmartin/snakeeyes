From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text FormattedErrors UnicodeFormat Memory WideText.
From SnakeEyes.CAPI Require Import UnicodeFormat WideText.
From SnakeEyes.CPython Require Import WcslenModel Thread DiagnosticInternal
  FormatErrorFrame FormatErrorApi CachedText UnicodeResult UnicodeNewStorage
  FromWideWord FromWideScanFrame FromWideFrame FromWidePublication FromWideRequests
  FromWideApi FromWideDiagnostics FromWideClients.
From SnakeEyes.Examples.WideText Require Import Code.
Require SnakeEyes.CAPI.VaList.

Local Open Scope Z_scope.

Section Linked.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable wide : wide_model W O E.
  Variable runtime inner : W -> option E -> iProp Σ.
  Variable receiver unicode owned : loc -> O -> iProp Σ.
  Variable m : model W O loc E.
  Variable em : error_format W O E.
  Variable project : VaList.projection Σ.
  Variable cls : O.

  (* Assemble the signed-input or unsigned-load implementation from
     entries and external services. Both exports share one constructor,
     cache, diagnostic call shape and publication protocol. *)
  Definition fw_linkage e links l new init N rt tbl d h f args fn get tls t :=
    (fw_cache_entries e (fr_runtime l) ∗ fw_writers e links l ∗
      text_cache (WideText.strings wide) runtime owned (fr_runtime l) ∗
      new_services token new init (fw_new e) N rt tbl ∗ fw_publication token wide runtime owned new init ∗
      diagnostic_entries d (fw_bad e) ∗ diagnostic_access runtime d ∗
      diagnostic_install runtime d (fw_file e) 2012 (fail wide BadArgument) ∗
      fw_range_scope e project h args ∗ fw_window e h inner receiver cls runtime ∗
      entries f args fn get tls ∗ thread_access inner tls t ∗
      services inner receiver owned em f t ∗
      via_list m inner receiver unicode owned project (format_make f))%I.

  Definition fw_messages := ∀ c w err after, c ∈ i32 -> ¬codepoint c ->
    fw_raised m em cls c w err after -> fail wide InvalidRange w err after.

  Lemma fw_link_calls e links l new init N rt tbl d h f args fn get tls t r api :
    fw_messages ->
    fntbl_entry api (fw_export e r) -∗ fntbl_entry (fw_max e) (fw_scanner e r) -∗
    fntbl_entry (fw_size e) wcslen_body -∗
    fw_linkage e links l new init N rt tbl d h f args fn get tls t -∗
    fw_calls wide runtime owned e links l r api.
  Proof.
    iIntros (Hraise) "Hfn Hscan Hsize (Hcache & Hwrite & Hcached & Hnew & Hpublish &
      Hbad & Haccess & Hinstall & Hscope & Hwindow & Hentries & Htls & Hservices & Hmake)".
    iPoseProof (fw_link_range e project h m em inner receiver unicode owned cls wide runtime
      f args fn get tls t Hraise with "Hscope Hwindow Hentries Htls Hservices Hmake") as "Hrange".
    iPoseProof (fw_link_internal wide runtime e d with "Hbad Haccess Hinstall") as "Hinternal".
    iPoseProof (fw_new_allocator token wide runtime owned e new init N rt tbl
      with "Hnew Hpublish") as "Hallocate".
    rewrite /fw_calls /fw_services. by iFrame.
  Qed.

  Theorem wp_client_from_wide_linked e links l new init N rt tbl d h f args fn get tls t client api :
    fw_messages -> fntbl_entry client (impl_client_from_wide api) -∗
    fntbl_entry api (fw_export e WideWord) -∗ fntbl_entry (fw_max e) (fw_scanner e WideWord) -∗
    fntbl_entry (fw_size e) wcslen_body -∗
    fw_linkage e links l new init N rt tbl d h f args fn get tls t -∗
    from_api wide runtime owned client.
  Proof.
    iIntros (Hraise) "Hclient Hfn Hscan Hsize Hlink".
    iApply (wp_client_from_wide_words wide runtime owned e links l with "Hclient").
    by iApply (fw_link_calls _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hraise
      with "Hfn Hscan Hsize Hlink").
  Qed.
End Linked.
