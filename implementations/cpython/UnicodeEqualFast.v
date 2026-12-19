From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary StringBuffers.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell Payload PayloadCall ASCIIMask
  UnicodeClass UnicodeUnit UnicodeJoinProbe UnicodeJoinSource UnicodeJoinText MemCompare UTF8ViewRead
  UnicodeEqualFrame UnicodeEqualView UnicodeEqualMemory UnicodeEqualDirect.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Fast.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  Definition ue_measure c bs := integer_field c i64 (character_count (byte_val <$> bs)).

  Lemma wps_ue_ascii e a b c f p x s q β bs Φ :
    class_ascii (ui_class x) = true -> uj_text x s ->
    reads_ptr (uj_source p x) (call_ptr (ue_data e) p) (ui_payload p x) -∗
    reads_size (uj_source p x) (call_ptr (ue_length e) p) (character_count s) -∗
    mem_compare (ue_memcmp e) -∗ pointer_word a p -∗ pointer_word b q -∗ ue_measure c bs -∗
    ue_stack f -∗ uj_source p x -∗ q ↦{β} scan_bytes bs -∗
    (pointer_word a p -∗ pointer_word b q -∗ ue_measure c bs -∗ ue_stack f -∗
      uj_source p x -∗ q ↦{β} scan_bytes bs -∗ Φ (i2v (same_text s (byte_val <$> bs)) i32)) -∗
    WPs Goto "#30" {{ ue_blocks e a b c f, Φ }}.
  Proof.
    iIntros (Ha Hx) "#Hd #Hlen #Hcmp Ha Hb Hc [Hslot Hrest] Hs Hstr Hnext".
    iPoseProof (read_payload_word a with "Hd") as "#Hdata".
    iPoseProof (read_cast with "Hdata") as "#Hget".
    iPoseProof (read_uj_value _ _ a with "Hlen") as "#Hsize".
    have Hwidth : class_width (ui_class x) = ByteWidth by destruct (ui_class x).
    iPoseProof (ue_payload p _ _ Hwidth Hx) as "#Hbuf".
    ue_go. iApply (wps_ue_direct with "Hsize Hget [] Hcmp [$Ha $Hs] Hb Hc Hslot Hstr").
    { by iApply ue_buffer_frame. }
    iIntros "[Ha Hs] Hb Hc Hslot Hstr".
    by iApply ("Hnext" with "Ha Hb Hc [$Hslot $Hrest] Hs Hstr").
  Qed.

  Lemma wps_ue_cached e links a b c f p k t α xs q β bs Φ :
    ue_view e = view_pointer links -> ue_cached_length e = view_length links ->
    t = byte_val <$> xs -> view_entries links -∗ mem_compare (ue_memcmp e) -∗
    pointer_word a p -∗ pointer_word b q -∗ ue_measure c bs -∗ ue_stack f -∗
    view_meta p k (character_count t) -∗ k ↦{α} terminated xs -∗ q ↦{β} scan_bytes bs -∗
    (pointer_word a p -∗ pointer_word b q -∗ ue_measure c bs -∗ ue_stack f -∗
      view_meta p k (character_count t) -∗ k ↦{α} terminated xs -∗
      q ↦{β} scan_bytes bs -∗ Φ (i2v (same_text t (byte_val <$> bs)) i32)) -∗
    WPs Goto "#28" {{ ue_blocks e a b c f, Φ }}.
  Proof.
    iIntros (Hview Hlen Hxs) "#Hentries #Hcmp Ha Hb Hc (Hascii & Hslot & Hrest)".
    iIntros "Hmeta Hdata Hstr Hnext".
    iPoseProof (ue_warm_reads _ a p k t α xs with "Hentries") as "[#Hsize #Hget]".
    iPoseProof (ue_warm_buffer a p k t α xs Hxs) as "#Hbuf".
    iEval (rewrite -Hview) in "Hget". iEval (rewrite -Hlen) in "Hsize".
    ue_go. iApply (wps_ue_direct with "Hsize Hget Hbuf Hcmp [$Ha $Hmeta $Hdata] Hb Hc Hslot Hstr").
    iIntros "(Ha & Hmeta & Hdata) Hb Hc Hslot Hstr".
    by iApply ("Hnext" with "Ha Hb Hc [$Hascii $Hslot $Hrest] Hmeta Hdata Hstr").
  Qed.
End Fast.
