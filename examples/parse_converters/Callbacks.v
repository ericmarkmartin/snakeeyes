From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects PathConversion ParseUnits ParseConverters
  PathGraph PathCodec PathTuple PathSchedule.
From SnakeEyes.Iris Require Import Contract Ownership GraphEdit ParseUnits ParseConverters PathScenario.
From SnakeEyes.CAPI Require Import AsciiConversion PathConversion ParseUnits ParseConverters PathLoans.
From SnakeEyes.Examples.ParseConverters Require Import Code Proof.

(* Three destinations are supplied at the call site. The format and
   argument count determine which of them the parser actually visits. *)
Section Cases.
  Context `{!refinedcG Σ}.
  Variable runtime : scene -> option nat -> iProp Σ.
  Variable receive own : loc -> nat -> iProp Σ.
  Local Notation parser := (parse_paths args model runtime receive own 3).
  Local Notation converter := (converter_api model runtime receive own).
  Local Notation source := (path_input receive).
  Local Notation slot := (path_slot model runtime source NULL_loc
    saved (strong own) cleared converter_binding).

  Variables client api h encode decode p q r : loc.
  Variables a b c : val.
  Local Notation ds := ([(encode,p,a);(decode,q,b);(decode,r,c)]).

  Lemma wp_exact s k f :
    fntbl_entry client (impl_client_convert_triple api) -∗ parser api -∗
    source h (input s) -∗ name f (format s) -∗
    converter BytesPath encode -∗ converter TextPath decode -∗
    saved p a -∗ saved q b -∗ saved r c -∗ runtime (start k) None -∗
    WP unit_call converter_args client (h,f,ds) {{ v,
      ⌜val_to_Z v i32 = Some (encode_result (λ _, 1) 0 (outcome (result s k))).1⌝ ∗
      source h (input s) ∗ name f (format s) ∗
      slots slot directions ds (outputs (result s k)) ∗
      runtime (final s k) (pending (outcome (result s k))) }}.
  Proof.
    iIntros "Hfn Hapi Hh Hf #He #Hd Hp Hq Hr Hw".
    iPoseProof (wp_convert_triple units runtime source slot client api
      with "Hfn Hapi") as "#H".
    iPoseProof (run_triple runtime source NULL_loc saved (strong own) cleared
      converter_binding name (unit_entry converter_args client) h f encode decode
      p q r a b c s k with "H Hh Hf He Hd Hp Hq Hr Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hout".
    iDestruct "Hout" as (out Hv) "(-> & $ & $ & $ & $)". done.
  Qed.

  Lemma wp_commit f :
    fntbl_entry client (impl_client_convert_triple api) -∗ parser api -∗
    source h pair_args -∗ name f (format Double) -∗
    converter BytesPath encode -∗ converter TextPath decode -∗
    saved p a -∗ saved q b -∗ saved r c -∗ runtime (start StringResult) None -∗
    WP unit_call converter_args client (h,f,ds) {{ v,
      ⌜val_to_Z v i32 = Some 1⌝ ∗ source h pair_args ∗ name f (format Double) ∗
      strong own p escaped_bytes ∗ strong own q new_text ∗ saved r c ∗
      runtime (final Double StringResult) None }}.
  Proof.
    iIntros "Hfn Hapi Hh Hf He Hd Hp Hq Hr Hw".
    iPoseProof (wp_exact Double StringResult f
      with "Hfn Hapi Hh Hf He Hd Hp Hq Hr Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & Hslots & $)".
    by iDestruct "Hslots" as "([_ $] & [_ $] & [_ $] & _)".
  Qed.

  Lemma wp_dispose f :
    fntbl_entry client (impl_client_convert_triple api) -∗ parser api -∗
    source h triple_args -∗ name f (format Rollback) -∗
    converter BytesPath encode -∗ converter TextPath decode -∗
    saved p a -∗ saved q b -∗ saved r c -∗ runtime (start StringResult) None -∗
    WP unit_call converter_args client (h,f,ds) {{ v,
      ⌜val_to_Z v i32 = Some 0⌝ ∗ source h triple_args ∗ name f (format Rollback) ∗
      cleared p ∗ cleared q ∗ saved r c ∗
      runtime (final Rollback StringResult) (Some value_error) }}.
  Proof.
    iIntros "Hfn Hapi Hh Hf He Hd Hp Hq Hr Hw".
    iPoseProof (wp_exact Rollback StringResult f
      with "Hfn Hapi Hh Hf He Hd Hp Hq Hr Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & Hslots & $)".
    by iDestruct "Hslots" as "([_ $] & [_ $] & [_ $] & _)".
  Qed.
End Cases.

Section Loans.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable address : nat -> loc.
  Local Notation state := (edit_state γ PathGraph.heap η).
  Local Notation h := (address triple_args).
  Definition handle p x := (⌜p = address x⌝ ∗ root γ x)%I.
  Local Notation converter := (converter_api model state handle handle).

  (* The exposed C precondition has just the tuple reference. In
     particular it does not ask the caller for two roots of receiver. *)
  Theorem wp_direct client api encode decode f p q r a b c :
    h.2 ≠ 0 ->
    fntbl_entry client (impl_client_convert_triple api) -∗
    internal γ η handle handle 3 api -∗
    root γ triple_args -∗ name f (format Rollback) -∗
    converter BytesPath encode -∗ converter TextPath decode -∗
    saved p a -∗ saved q b -∗ saved r c -∗ state (start StringResult) None -∗
    WP unit_call converter_args client (h,f,[(encode,p,a);(decode,q,b);(decode,r,c)]) {{ v,
      ⌜val_to_Z v i32 = Some 0⌝ ∗ root γ triple_args ∗ name f (format Rollback) ∗
      cleared p ∗ cleared q ∗ saved r c ∗
      state (final Rollback StringResult) (Some value_error) }}.
  Proof.
    iIntros (Hvalid) "Hfn Hapi Ht Hf He Hd Hp Hq Hr Hw".
    iPoseProof (expose_parser γ η handle handle 3 api with "Hapi") as "Hpublic".
    { by iIntros (arg x) "[_ $]". }
    iPoseProof (wp_dispose state handle handle client api h encode decode p q r a b c f
      with "Hfn Hpublic [Ht] Hf He Hd Hp Hq Hr Hw") as "H".
    { iFrame. by iSplit. }
    iApply (wp_wand with "H"). by iIntros (v) "($ & (_ & _ & $) & $)".
  Qed.
End Loans.
