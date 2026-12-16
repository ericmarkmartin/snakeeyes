From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Text.
From SnakeEyes.CPython Require Import GCHeader GCTrackFrame NoMemoryGuard ReserveState
  InitReserve UnicodeClass UnicodeNewFrame UnicodeNewStorage CachedText Retain
  UnicodeSliceFrame UnicodeSliceLoan UnicodeSliceApi UnicodeSliceIdentity UnicodeSliceClients
  UnicodeKindFrame UnicodeSliceBuilders UnicodeFromASCII UnicodeASCIIApi UnicodeASCIIReserve.
Require SnakeEyes.CPython.ContainerCode SnakeEyes.CPython.UnicodeFromCode.
Require SnakeEyes.Examples.Text.Code.

Section Client.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : text_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.

  Definition uk_tables u new rt inner c :=
    if class_ascii c then
      uka_loans model inner owned token oom gc d t interp cls mt new rt
    else uk_api model inner owned (uk_unit u c) c.

  (* A receiver row carries only the services needed by its width.
     Every ASCII row uses the reserve-backed constructor. The switch
     for a wider row consumes just its selected UCS entry. *)
  Theorem wp_client_substring_constructors client api e f a u get inc links new h N rt tbl :
    runtime_global h = reserve_runtime d ->
    fntbl_entry client (Code.impl_client_substring api) -∗
    fntbl_entry api (ul_body e) -∗
    fntbl_entry (ul_length e) ContainerCode.impl_PyUnicode_GET_LENGTH -∗
    fntbl_entry (ul_from_kind e) (uk_body u) -∗
    uka_entries (ul_from_ascii e) a links new rt -∗
    new_services token new h (uka_new a) N rt tbl -∗
    recovery_entries oom gc d (nu_nomemory new) -∗
    ul_rows_by model runtime receiver e links (uk_tables u new rt) -∗
    ul_whole_entries (ul_same e) f get inc -∗ ul_types model runtime receiver f -∗
    argument_counts runtime receiver owned -∗ ul_clones model runtime receiver owned f -∗
    ul_errors model runtime e -∗
    fntbl_entry (ul_empty e) (UnicodeFromCode.impl_unicode_get_empty rt) -∗
    text_cache model runtime owned rt -∗ substring_spec model runtime receiver owned client.
  Proof.
    iIntros (Hrt) "Hclient Hapi Hlen #Hkind #Hascii #Hsvc #Hoom Hrows
      Hwhole Htypes Hcounts Hclone Hbad Hempty Hcache".
    iPoseProof "Hascii" as "(_ & _ & _ & _ & #Hrt & _)".
    iApply (wp_client_substring_api with "Hclient Hapi Hlen [Hrows]
      Hwhole Htypes Hcounts Hclone Hbad Hempty Hrt Hcache").
    iApply (ul_rows_from with "[] Hrows").
    iIntros "!>" (inner c) "Htable". rewrite /uk_tables.
    destruct (class_ascii c) eqn:Ha.
    - have -> : c = CompactASCII by destruct c.
      by iApply (wp_ascii_reserved_builder _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hrt
        with "Hascii Hsvc Hoom Htable").
    - iApply (wp_ul_builder _ _ _ _ u). rewrite /uk_entries Ha. by iFrame "Hkind Htable".
  Qed.
End Client.
