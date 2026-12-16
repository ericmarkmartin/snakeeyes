From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Codecs Conversion Integral
  IntegralMethods Methods TruncMethod NumberLong LongConversion LongInput LongText BufferAccess
  BufferSnapshot LongBuffer.
From SnakeEyes.CAPI Require Import Unary Reference Conversion NumberLong.
From SnakeEyes.Examples.Conversion Require Import Code NumberLong LongInput.
Local Open Scope Z_scope.

Section Buffers.
  Context `{!refinedcG Σ} {W Slot E B K T : Type} `{Countable Id}.
  Variable methods : method_model W Id Slot E.
  Variable p : integral_methods W Id E.
  Variable warning : method_target Id -> effect W unit E.
  Variable m : buffer_input W Id B K T E.
  Variable select : W -> Id -> surface.
  Variable make_text : Id -> text -> effect W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Local Notation model := (from_buffers m select make_text).
  Local Notation other := (other_input methods p warning (read_decimal model)).
  Local Notation contract := (long_spec p other runtime receiver owned).
  Local Notation parser_of := (parser (decimal_parser m)).
  Local Notation ints := (integers parser_of).
  Local Notation run := (from_export m).
  Local Notation get := (acquire (access m)).
  Local Notation close := (BufferAccess.release (access m)).
  Local Notation copy := (input_call (codecs m) (CopyBytes Bytes)).
  Local Notation drop := (LongConversion.release parser_of).
  Local Notation post := (conversion_post runtime receiver owned).

  Definition tries_buffer x w :=
    long_route p x w = OtherInput ∧ find_special (method_attrs methods) trunc_name w x = None ∧
    select w x = Exporter.

  Lemma wp_export_client client api q x w (P : api_result Id E -> W -> Prop) :
    tries_buffer x w -> (∀ out after, run x w out after -> P out after) ->
    fntbl_entry client (impl_client_long api) -∗ contract api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ post q x P }}.
  Proof.
    iIntros ([Hr [Hnone Hkind]] Hwiden) "Hfn Hapi Hq Hw".
    iPoseProof (wp_sized_client methods p warning model runtime receiver owned client api q x w
      Hr Hnone with "Hfn Hapi Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]". iDestruct "H" as (out after Hstep) "Hv".
    iExists out, after. iFrame. iPureIntro. apply Hwiden.
    change (parse_surface model x (select w x) w out after) in Hstep. by rewrite Hkind in Hstep.
  Qed.

  Corollary wp_export_refusal client api q x w old ready :
    tries_buffer x w -> effect_at (get x 0) w (Raised old) ready ->
    fntbl_entry client (impl_client_long api) -∗ contract api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ post q x (reject (type_error m x old) ready) }}.
  Proof.
    intros Ht Hg. apply (wp_export_client client api q x w); first done.
    intros out after. by rewrite (export_refused m x w old ready Hg).
  Qed.

  Corollary wp_export_value client api q x w i ready data n :
    tries_buffer x w -> effect_at (get x 0) w (Returned i) ready ->
    image m ready i = Some data -> character_count data <= 6000 ->
    LongLiteral.evaluate 10 data = Some n -> preserves_result m i ->
    fntbl_entry client (impl_client_long api) -∗ contract api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ post q x (λ out after,
      (run x w out after ∧ match out with
      | Returned y => exact_integer ints after y ∧ integer_payload ints after y = Some n
      | Raised _ => True end)%type) }}.
  Proof.
    intros Ht Hg Himage Hlen Hval Hstable. apply (wp_export_client client api q x w); first done.
    intros [y|e] after Hrun; last done. split; first done.
    exact (export_value m x w i ready data y after n Hg Himage Hlen Hval Hstable Hrun).
  Qed.

  Corollary wp_export_copy_error client api q x w i ready data e mid after :
    tries_buffer x w -> effect_at (get x 0) w (Returned i) ready ->
    sampled (image m) i ready data -> effect_at (copy data) ready (Raised e) mid ->
    (∀ last, close i (Some e) mid last ↔ last = after) ->
    fntbl_entry client (impl_client_long api) -∗ contract api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ v, receiver q x ∗ new_ref_result runtime owned (Raised e) after v }}.
  Proof.
    intros [Hr [Hnone Hkind]] Hg Hdata Hcopy Hd.
    apply (wp_long_known_client p other runtime receiver owned client api q x w (Raised e) after).
    intros out last. rewrite (long_other p other x w Hr)
      (parse_when_absent methods p warning (read_decimal model) x w Hnone).
    rewrite /read_decimal /from_buffers /= Hkind.
    exact (export_copy_error m x w i ready data e mid after Hg Hdata Hcopy Hd out last).
  Qed.

  (* The diagnostic uses the captured bytes. The helper and the
     provisional integer's destructor can change the source buffer
     and the release method chosen for its provider. *)
  Theorem wp_partial_export client api q x w i ready tmp data copied value parsed :
    tries_buffer x w -> effect_at (get x 0) w (Returned i) ready ->
    sampled (image m) i ready data -> effect_at (copy data) ready (Returned tmp) copied ->
    In 0 data ->
    (∀ r pos last, from_string parser_of (Runtime.LongInput.prefix data) 10 copied r last pos ↔
      r = Returned value ∧ pos = Some (length (Runtime.LongInput.prefix data)) ∧ last = parsed) ->
    fntbl_entry client (impl_client_long api) -∗ contract api -∗ receiver q x -∗ runtime w None -∗
    WP call_ptr client q {{ post q x (λ out after,
      (∃ last e diagnosed end_copy,
        drop value None parsed last ∧
        diagnose (decimal_parser m) (InvalidBytes (firstn 200 data)) None last e diagnosed ∧
        drop tmp (Some e) diagnosed end_copy ∧ close i (Some e) end_copy after ∧ out = Raised e)%type) }}.
  Proof.
    intros Ht Hg Hdata Hcopy Hz Hp. apply (wp_export_client client api q x w); first done.
    intros out after. by rewrite (partial_copy m x w i ready tmp data copied value parsed
      Hg Hdata Hcopy Hz Hp).
  Qed.
End Buffers.
