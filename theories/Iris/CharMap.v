From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs CodecRegistry CharMap.
From SnakeEyes.Iris Require Import Contract.
Require SnakeEyes.Runtime.StatefulDecode.

Section CharMap.
  Context {Σ : gFunctors} {W O E H B N P : Type}.
  Variable model : charmap_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable mapping : H -> option O -> iProp Σ.
  Variable bytes : B -> text -> iProp Σ.
  Variable name : N -> option text -> iProp Σ.
  Variable errors : P -> option text -> iProp Σ.
  Local Notation result := (api_result O E).

  Definition build_spec (entry : binding Σ H result) :=
    unary_spec runtime receiver (build_map model) entry.

  Definition encode_spec (entry : binding Σ (H * H) result) :=
    unary_spec runtime (λ p arg, receiver p.1 arg.1 ∗ mapping p.2 arg.2)%I
      (λ arg, encode_map model arg.1 arg.2) entry.

  Definition decode_spec (entry : binding Σ (B * H * P) result) :=
    unary_spec runtime
      (λ p arg, bytes p.1.1 arg.1.1 ∗ mapping p.1.2 arg.1.2 ∗ errors p.2 arg.2)%I
      (λ arg, decode_map model arg.1.1 arg.1.2 arg.2) entry.

  Definition adapter_spec op (entry : binding Σ (H * N * P) result) :=
    unary_spec runtime
      (λ p arg, receiver p.1.1 arg.1.1 ∗ name p.1.2 arg.1.2 ∗ errors p.2 arg.2)%I
      (λ arg, apply_adapter model op arg.1.1 arg.1.2 arg.2) entry.

  (* The binding selects a representation for the shared encoding
     name and supplies the read permission used by the decoder. *)
  Definition default_name_spec (get : binding Σ unit N) : iProp Σ :=
    (□ run get tt (λ q, name q (Some default_name)))%I.

  Definition default_post p q r x data (out : result) : iProp Σ :=
    (receiver p x ∗ name q (Some default_name) ∗ errors r None ∗
      ∃ after, runtime after (pending_error out) ∗
      ⌜match out with
       | Returned obj => string_view (strings (codecs model)) after obj data
       | Raised _ => True
       end⌝)%I.

  Lemma run_default_bytes entry p q r x input data w :
    buffer (codecs model) Bytes w x = Some input ->
    StatefulDecode.parse StatefulDecode.U8 StatefulDecode.Native false input = Some (data, []) ->
    adapter_spec FromBuffer entry -∗ receiver p x -∗ name q (Some default_name) -∗
    errors r None -∗ runtime w None -∗
    run entry (p,q,r) (default_post p q r x data).
  Proof.
    iIntros (Hx Hparse) "#Hapi Hp Hq Hr Hw".
    iPoseProof ("Hapi" $! (p,q,r) (x,Some default_name,None) w with "[Hp Hq Hr] Hw")
      as "Hcall"; first by iFrame.
    iApply (run_wand with "Hcall"). iIntros (out) "H".
    iDestruct "H" as (after Hout) "(($ & $ & $) & Hw)".
    iExists after. iFrame. iPureIntro. destruct out; last done. eapply default_bytes; eassumption.
  Qed.

  Lemma run_default_decode get entry p r x input data w :
    buffer (codecs model) Bytes w x = Some input ->
    StatefulDecode.parse StatefulDecode.U8 StatefulDecode.Native false input = Some (data, []) ->
    default_name_spec get -∗ adapter_spec FromBuffer entry -∗
    receiver p x -∗ errors r None -∗ runtime w None -∗
    run get tt (λ q, run entry (p,q,r) (default_post p q r x data)).
  Proof.
    iIntros (Hx Hparse) "#Hget Hapi Hp Hr Hw".
    iApply (run_wand with "Hget"). iIntros (q) "Hq".
    by iApply (run_default_bytes entry p q r x input data w Hx Hparse with "Hapi Hp Hq Hr Hw").
  Qed.

  Lemma run_latin1 entry p q r input policy w :
    decode_spec entry -∗ bytes p input -∗ mapping q None -∗ errors r policy -∗ runtime w None -∗
    run entry (p,q,r) (λ out, bytes p input ∗ mapping q None ∗ errors r policy ∗
      ∃ after, runtime after (pending_error out) ∗
      ⌜match out with
       | Returned obj => string_view (strings (codecs model)) after obj input
       | Raised _ => True
       end⌝)%I.
  Proof.
    iIntros "#Hapi Hp Hq Hr Hw".
    iPoseProof ("Hapi" $! (p,q,r) (input,None,policy) w with "[Hp Hq Hr] Hw")
      as "Hcall"; first by iFrame.
    iApply (run_wand with "Hcall"). iIntros (out) "H".
    iDestruct "H" as (after Hout) "(($ & $ & $) & Hw)".
    iExists after. iFrame. iPureIntro. destruct out; last done. exact (proj2 Hout).
  Qed.
End CharMap.
