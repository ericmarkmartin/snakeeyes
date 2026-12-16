From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text StringBuffers SysObjects SysOutput
  UnicodeFormat FormatStream.
From SnakeEyes.Iris Require Import Contract Effects Reference Adoption MessageProduction
  Indicator LengthConversion StreamRoute StreamWrite.
Require SnakeEyes.Iris.FormatStream SnakeEyes.Iris.SavedIndicator.
From SnakeEyes.CAPI Require Import Unary Binding Reference ObjectCall BuildInput BuildCall
  FormatArgs UnicodeFormat MessageLink.
Require SnakeEyes.CAPI.VaList.
From SnakeEyes.CPython Require Import Thread SysFormatCode SysFormatBinding SysRoute SysFormat.

Section Services.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : output_model W O E.
  Variable buffers : buffer_model W O loc E.
  Variable channel : stream.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Variable ptr : O -> loc.
  Variable window : loc -> text -> iProp Σ.
  Variable e : stream_symbols.
  Variable key fp : loc.
  Local Notation hold := (held pointer_value owned).

  (* The services are stated on the C calls, including their arguments
     and return conventions. The callbacks may change the runtime. *)
  Definition get_file :=
    (□ ∀ w, runtime w None -∗
      WP call_ptr (stream_lookup e) key
        {{ object_post runtime owned (target m channel w) }})%I.
  Definition write_method :=
    (□ ∀ file msg w, hold file -∗ hold msg -∗ runtime w None -∗
      WP method_call e (ptr file) (ptr msg)
        {{ v, (hold file ∗ hold msg) ∗ object_post runtime owned (SysOutput.write m file msg w) v }})%I.
  Definition borrow_utf8 :=
    (□ ∀ msg w, hold msg -∗ runtime w None -∗
      WP call_ptr (stream_decode e) (ptr msg) {{ v, ∃ out after,
        utf8_value out v ∗ ⌜utf8_view buffers msg w out after⌝ ∗
        cache_post hold window msg out ∗ runtime after (pending out) }})%I.
  Definition put_bytes :=
    (□ ∀ p bytes w, window p bytes -∗ runtime w None -∗
      WP Call (Val (stream_raw e)) [Val p; Val fp] {{ _, ∃ after,
        ⌜fputs m channel (c_prefix bytes) None w after⌝ ∗ window p bytes ∗ runtime after None }})%I.

  Definition io := (get_file ∗ write_method ∗ borrow_utf8 ∗ put_bytes)%I.

  Lemma lookup_ready :
    get_file -∗ lookup_spec m channel runtime hold (lookup runtime owned e key).
  Proof.
    iIntros "#Hget !>" (w) "Hw".
    iPoseProof ("Hget" with "Hw") as "H".
    iEval (rewrite (object_effect_equiv runtime owned
      (λ _ : unit, call_ptr (stream_lookup e) key) (target m channel) tt w)) in "H".
    iPoseProof (run_capture with "H") as "H".
    iApply (run_effect_wand with "H"). by iIntros ([x|err] after _) "[_ $]".
  Qed.

  Lemma write_ready :
    write_method -∗ write_spec m runtime hold (write runtime owned ptr e).
  Proof.
    iIntros "#Hwrite !>" (file msg w) "Hfile Hmsg Hw".
    iPoseProof ("Hwrite" with "Hfile Hmsg Hw") as "H".
    iEval (rewrite (object_resources_equiv runtime owned
      (λ x, method_call e (ptr file) (ptr x)) (SysOutput.write m file msg)
      msg w (hold file ∗ hold msg)%I)) in "H".
    iPoseProof (run_capture with "H") as "H".
    iApply (run_effect_wand with "H"). by iIntros (out after _) "[[$ $] $]".
  Qed.

  Lemma cache_ready :
    borrow_utf8 -∗ cache_spec runtime hold buffers window (cache ptr e).
  Proof.
    iIntros "#Hcache !>" (msg w) "Hmsg Hw".
    iApply (wp_wand with "(Hcache Hmsg Hw)"). iIntros (v) "H".
    iDestruct "H" as (out after) "(Hv & %Hview & Hmsg & Hw)".
    iExists out. iFrame "Hv". iExists after. by iFrame.
  Qed.

  Lemma raw_ready :
    put_bytes -∗ raw_spec m channel runtime window (raw e fp).
  Proof.
    iIntros "#Hraw !>" (p data w) "Hp Hw".
    iApply (wp_wand with "(Hraw Hp Hw)"). iIntros (v) "H".
    iDestruct "H" as (after Hput) "[Hp Hw]".
    iExists after. iFrame. by iPureIntro.
  Qed.

  Variable t : loc.
  Variable reference : option E -> val -> iProp Σ.
  Definition management :=
    (take_spec runtime reference (take e t) ∗
     replace_spec runtime reference (discard m) (put e t) ∗
     clear_spec runtime (SysObjects.clear (sys m)) (reset e t) ∗
     drop_value_spec runtime hold (SysObjects.release (sys m)) (drop ptr e))%I.

  Lemma ready :
    management -∗ io -∗
    Iris.FormatStream.services m buffers channel runtime hold reference
      (take e t) (put e t) (drop ptr e) (reset e t) (lookup runtime owned e key)
      (write runtime owned ptr e) window (cache ptr e) (raw e fp).
  Proof.
    iIntros "(Htake & Hput & Hreset & Hdrop) (Hget & Hwrite & Hcache & Hraw)".
    iFrame "Htake Hput Hreset Hdrop". iSplitL "Hget"; first by iApply lookup_ready.
    iSplitL "Hwrite"; first by iApply write_ready.
    iSplitL "Hcache"; [by iApply cache_ready|by iApply raw_ready].
  Qed.

  Variable u : model W O loc E.
  Variable receiver unicode : loc -> O -> iProp Σ.
  Variable project : VaList.projection Σ.
  Local Notation args_at := (BuildCall.cursor args project).
  Local Notation inputs := (loans receiver unicode).

  Definition cursor_spec fn :=
    Iris.FormatStream.spec m buffers channel runtime fmt args_at inputs (operation u)
      (projected_binding (sys_format fn key fp) (λ _, tt)).

  Theorem wp_stream_cursor fn tls :
    fntbl_entry fn (stream_body e) -∗
    fntbl_entry (stream_thread e) (impl__PyThreadState_GET tls) -∗
    thread_access runtime tls t -∗ file_code runtime owned ptr e -∗
    management -∗ io -∗
    via_list u runtime receiver unicode owned project (stream_build e) -∗
    cursor_spec fn.
  Proof.
    iIntros "#Hfn #Htls #Haccess #Hcode Hmanage Hio Hmake".
    iPoseProof (wp__PyThreadState_GET with "Htls Haccess") as "#Hget".
    iPoseProof (ready with "Hmanage Hio") as "Hservice".
    iPoseProof (producer u runtime receiver unicode owned args_at
      (cursor_call (stream_build e)) with "Hmake") as "Hprod".
    iPoseProof (Iris.FormatStream.from_services m buffers channel runtime hold fmt
      args_at inputs (operation u) reference (take e t) (put e t)
      (produce runtime owned (cursor_call (stream_build e))) (drop ptr e)
      (reset e t) (lookup runtime owned e key) (write runtime owned ptr e)
      window (cache ptr e) (raw e fp) with "Hservice Hprod") as "#H".
    iIntros "!>" ([f va] x saved w) "Hin Hw".
    iApply (wp_sys_format runtime owned ptr e fn t key fp f va w saved
      (λ _, Iris.SavedIndicator.post runtime (discard m)
        (Iris.FormatStream.given fmt args_at inputs)
        (Iris.FormatStream.action m buffers channel (operation u)) (f,va) x saved w)
      with "Hfn Hget Hcode Hw").
    iIntros "Hw". by iApply ("H" with "Hin Hw").
  Qed.
End Services.
