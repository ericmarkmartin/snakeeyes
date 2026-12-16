From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text StringBuffers SysObjects SysOutput FormatStream.
From SnakeEyes.Iris Require Import Contract Bind Effects Reference Indicator LengthConversion
  RootedCleanup MessageProduction SavedIndicator StreamRoute StreamWrite.

Section Output.
  Context {Σ : gFunctors} {W O B E F A X V : Type}.
  Variable m : output_model W O E.
  Variable buffers : buffer_model W O B E.
  Variable channel : stream.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable fmt : F -> X -> iProp Σ.
  Variable source : A -> X -> iProp Σ.
  Variable loans : X -> iProp Σ.
  Variable message : X -> effect W O E.
  Local Notation status := (api_result unit E).

  Definition given (a : F * A) := inputs fmt source loans a.1 a.2.
  Definition action x := display m buffers channel (message x).
  Definition spec := SavedIndicator.spec runtime (discard m) given action.

  Variable reference : option E -> V -> iProp Σ.
  Variable take : program Σ V.
  Variable put : binding Σ V unit.
  Variable make : binding Σ (F * A) (api_result O E).
  Variable drop : binding Σ O unit.

  Definition send_to (use : binding Σ O status) := chain_binding make (cleanup_binding use drop).

  (* Keep all inputs on a failed rendering. On success drop the message
     only after the stream has been released, with the right indicator. *)
  Lemma body (use : binding Σ O status) :
    MessageProduction.spec runtime hold fmt source loans message make -∗
    StreamRoute.spec m channel runtime hold (fallback_bytes m buffers channel) use -∗
    drop_value_spec runtime hold (SysObjects.release (sys m)) drop -∗
    body_spec runtime given action (send_to use).
  Proof.
    iIntros "#Hmake #Huse #Hdrop !>" ([f b] x w) "Hin Hw".
    iPoseProof ("Hmake" $! f b x w with "Hin Hw") as "H".
    iApply (run_then_drop runtime hold (SysObjects.release (sys m)) drop use
      make (f,b) (message x) (FormatStream.deliver m buffers channel) w _
      (λ _, given (f,b) x) with "Hdrop H").
    - by iIntros (e mid _) "[$ _]".
    - iIntros (msg mid _) "[Hin Hmsg] Hw".
      iApply (run_effect_wand with "(Huse Hmsg Hw)"). iIntros (out after _) "$". iExact "Hin".
  Qed.

  Variable reset : program Σ unit.
  Variable lookup : program Σ (api_result O E).
  Variable write : O -> binding Σ O (api_result O E).
  Variable window : B -> text -> iProp Σ.
  Variable cache : binding Σ O (api_result (B * text) E).
  Variable raw : binding Σ B status.

  Definition services :=
    (take_spec runtime reference take ∗ replace_spec runtime reference (discard m) put ∗
     clear_spec runtime (SysObjects.clear (sys m)) reset ∗
     lookup_spec m channel runtime hold lookup ∗ write_spec m runtime hold write ∗
     cache_spec runtime hold buffers window cache ∗ raw_spec m channel runtime window raw ∗
     drop_value_spec runtime hold (SysObjects.release (sys m)) drop)%I.

  Definition route :=
    StreamRoute.deliver reset lookup (transmit write drop) (recover cache raw) drop.
  Definition implement :=
    SavedIndicator.implement take put (send_to route).

  Theorem from_services :
    services -∗ MessageProduction.spec runtime hold fmt source loans message make -∗ spec implement.
  Proof.
    iIntros "(Htake & Hput & Hclear & Hlookup & Hwrite & Hcache & Hraw & #Hdrop) Hmake".
    iPoseProof (transmit_ready m runtime hold write drop with "Hwrite Hdrop") as "Htransmit".
    iPoseProof (recover_ready m channel runtime hold buffers window cache raw
      with "Hcache Hraw") as "Hrecover".
    iPoseProof (StreamRoute.from_services m channel runtime hold (fallback_bytes m buffers channel)
      reset lookup (transmit write drop) (recover cache raw) drop
      with "Hclear Hlookup Htransmit Hrecover Hdrop") as "Hroute".
    iApply (SavedIndicator.from_services runtime (discard m) given action reference take put
      (send_to route) with "Htake Hput").
    by iApply (body with "Hmake Hroute Hdrop").
  Qed.
End Output.
