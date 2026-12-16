From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text StringBuffers SysObjects SysOutput UnicodeFormat.
From SnakeEyes.Iris Require Import Contract Bind Adoption LengthConversion StreamRoute StreamWrite.
Require SnakeEyes.Iris.FormatStream SnakeEyes.Iris.Reference SnakeEyes.Iris.BuildCall.
From SnakeEyes.CAPI Require Import Binding Reference Exception Indicator ObjectCall
  BuildInput BuildCall FormatArgs UnicodeFormat MessageLink FormatStream.

Section Output.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : output_model W O E.
  Variable buffers : buffer_model W O loc E.
  Variable channel : stream.
  Variable u : model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver unicode owned : loc -> O -> iProp Σ.
  Variable errors : loc -> E -> iProp Σ.
  Variable get set reset : loc.
  Local Notation hold := (held pointer_value owned).
  Local Notation reference := (Iris.Reference.optional_owned pointer_value errors).
  Variable drop : binding Σ O unit.
  Variable lookup : program Σ (api_result O E).
  Variable write : O -> binding Σ O (api_result O E).
  Variable window : loc -> text -> iProp Σ.
  Variable cache : binding Σ O (api_result (loc * text) E).
  Variable raw : binding Σ loc (api_result unit E).

  Definition take : program Σ val :=
    projected_binding (λ _, Call (Val get) []) id.
  Definition replace : binding Σ val unit :=
    projected_binding (λ v, Call (Val set) [Val v]) (λ _, tt).

  Definition services :=
    (get_raised_spec runtime errors get ∗
     set_raised_spec runtime errors (discard m) set ∗
     clear_spec runtime (SysObjects.clear (sys m)) reset ∗
     lookup_spec m channel runtime hold lookup ∗ write_spec m runtime hold write ∗
     cache_spec runtime hold buffers window cache ∗ raw_spec m channel runtime window raw ∗
     drop_value_spec runtime hold (SysObjects.release (sys m)) drop)%I.

  Definition worker {B} (make : format_arg * B -> expr) :=
    Iris.FormatStream.implement take replace (produce runtime owned make) drop
      (clear_entry reset) lookup write cache raw.

  (* The stream helper can consume either a physical argument vector
     or an existing cursor. The stream itself is looked up at run time. *)
  Lemma link {B} (source : B -> input O -> iProp Σ) make entry :
    services -∗
    Iris.BuildCall.spec runtime fmt source (loans receiver unicode)
      (loans receiver unicode) (operation u) (object_binding owned make) -∗
    realizes (worker make) entry -∗
    Iris.FormatStream.spec m buffers channel runtime fmt source
      (loans receiver unicode) (operation u) entry.
  Proof.
    iIntros "(Hget & Hset & Hclear & Hbody) Hctor #Hcode".
    iEval (rewrite get_raised_spec_equiv) in "Hget".
    iEval (rewrite set_raised_spec_equiv) in "Hset".
    iEval (rewrite clear_spec_equiv) in "Hclear".
    iPoseProof (producer u runtime receiver unicode owned source make with "Hctor") as "Hmake".
    iPoseProof (Iris.FormatStream.from_services m buffers channel runtime hold fmt source
      (loans receiver unicode) (operation u) reference take replace (produce runtime owned make)
      drop (clear_entry reset) lookup write window cache raw
      with "[$Hget $Hset $Hclear $Hbody] Hmake") as "#H".
    iIntros "!>" (a x saved w) "Hin Hw".
    iApply ("Hcode" $! a). by iApply ("H" with "Hin Hw").
  Qed.

  Theorem direct_entry ks make entry :
    services -∗ UnicodeFormat.api u runtime receiver unicode owned ks make -∗
    realizes (worker (build_call make)) (binding_of entry) -∗
    api m buffers u runtime receiver unicode channel ks entry.
  Proof. apply (link (FormatStream.direct ks)). Qed.

  Theorem cursor_entry project make entry :
    services -∗ via_list u runtime receiver unicode owned project make -∗
    realizes (worker (cursor_call make)) entry -∗
    Iris.FormatStream.spec m buffers channel runtime fmt (BuildCall.cursor args project)
      (loans receiver unicode) (operation u) entry.
  Proof. apply (link (BuildCall.cursor args project)). Qed.
End Output.
