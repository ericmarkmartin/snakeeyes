From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text FormatSyntax FormatFields FormatRead.
From SnakeEyes.Iris Require Import Contract BuildCall ArgumentReader.
From SnakeEyes.CAPI Require Import CString BuildInput BuildCall FormatArgs VarargReader.
Require SnakeEyes.CAPI.VaList SnakeEyes.CAPI.Vararg.

(* Tokens carry only the promoted values read from the actual stream.
   Width and precision precede the operand. Both pointers of %V are
   always read, even when the fallback isn't used. *)
Definition chunk := (token * list VaList.argument)%type.
Section Token.
  Context {O : Type}.
  Definition erase (p : piece O) : chunk := (shape p, arguments p).
  Definition plan (x : input O) := erase <$> x.2.
  Lemma count (p : piece O) : length (arguments p) = arity (shape p).
  Proof. by destruct p as [| |[f [] []] []]. Qed.

  Theorem decode (x : input O) : accepts (max_int ssize_t) x.1 x.2 ->
    FormatRead.decode x.1 (args x) = Some (plan x).
  Proof. intros [H _]. by apply (decode_plan arguments count). Qed.

  Theorem recover (x : input O) ks vs :
    accepts (max_int ssize_t) x.1 x.2 ->
    kinds x = ks -> Forall2 Vararg.denotes vs (args x) ->
    (unpack_all ks vs ≫= FormatRead.decode x.1) = Some (plan x).
  Proof.
    intros H Hk Hv. rewrite (unpack_stream _ _ _ Hk Hv). by apply decode.
  Qed.

  Corollary determined (x y : input O) ks vs :
    x.1 = y.1 ->
    accepts (max_int ssize_t) x.1 x.2 -> accepts (max_int ssize_t) y.1 y.2 ->
    kinds x = ks -> kinds y = ks ->
    Forall2 Vararg.denotes vs (args x) -> Forall2 Vararg.denotes vs (args y) ->
    plan x = plan y.
  Proof.
    intros He Hx Hy Hkx Hky Hvx Hvy. have H := recover x ks vs Hx Hkx Hvx.
    rewrite He (recover y ks vs Hy Hky Hvy) in H. by injection H.
  Qed.

  Context `{!refinedcG Σ}.
  Definition direct ks := reader bytes (stream ks) FormatRead.decode.
  Definition cursor project := reader bytes (VaList.active project) FormatRead.decode.

  Lemma read {B} (supplied : B -> list VaList.argument -> iProp Σ) :
    ⊢ read_spec (fmt (O:=O)) (λ v x, supplied v (args x)) plan
      (reader bytes supplied FormatRead.decode).
  Proof.
    apply (read_inputs bytes supplied FormatRead.decode
      (λ x, accepts (max_int ssize_t) x.1 x.2) fst args plan). apply decode.
  Qed.

  Lemma read_direct ks :
    ⊢ read_spec (fmt (O:=O)) (BuildCall.physical args ks) plan (direct ks).
  Proof. exact (read (stream ks)). Qed.

  Lemma read_cursor project :
    ⊢ read_spec (fmt (O:=O)) (BuildCall.cursor args project) plan (cursor project).
  Proof. exact (read (VaList.active project)). Qed.
End Token.
