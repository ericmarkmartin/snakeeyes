From Stdlib Require Import List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Writer UnicodeFormat.

(* Local determinacy rules. Only the reached prefix needs a
   specification. A failed job puts no constraints on later ones. *)
Section Writer.
  Context {W O E : Type}.
  Variable m : Writer.writer W O E.

  Lemma put_at source data prefix w status mid :
    effect_at (append m prefix source data) w status mid ->
    effect_at (put m source data prefix) w
      (match status with Returned _ => Returned data | Raised e => Raised e end) mid.
  Proof.
    intros H out after. split.
    - intros (r & Hwrite & ->). by apply H in Hwrite as [-> ->].
    - intros [-> ->]. exists status. split; last done. by apply H.
  Qed.

  Lemma written_at (job : instruction W E) jobs data prefix w mid out final :
    effect_at (job prefix) w (Returned data) mid ->
    effect_at (run m jobs (prefix ++ data)) mid out final ->
    effect_at (run m (job :: jobs) prefix) w out final.
  Proof.
    intros Hstep Hnext r after. split.
    - intros (s & cur & Hs & H). apply Hstep in Hs as [-> ->]. by apply Hnext.
    - intros [-> ->]. exists (Returned data),mid. split; [by apply Hstep|by apply Hnext].
  Qed.

  Lemma aborted_at (job : instruction W E) jobs prefix w mid e final :
    effect_at (job prefix) w (Raised e) mid ->
    (forall after, discard m prefix e mid after <-> after = final) ->
    effect_at (run m (job :: jobs) prefix) w (Raised e) final.
  Proof.
    intros Hstep Hdrop r after. split.
    - intros (s & cur & Hs & H). apply Hstep in Hs as [-> ->].
      destruct H as [-> H]. by apply Hdrop in H.
    - intros [-> ->]. exists (Raised e),mid. split; first by apply Hstep.
      split; last by apply Hdrop. done.
  Qed.
End Writer.

Section Unicode.
  Context {W O E P : Type}.
  Variable m : model W O P E.

  Lemma existing_at transform obj raw prefix w answer mid :
    string_view (strings m) w obj raw ->
    effect_at (put (writer m) (Some obj) (transform raw) prefix) w answer mid ->
    effect_at (existing m transform obj prefix) w answer mid.
  Proof.
    intros [Hraw Hvalid] Hwrite r after. split.
    - intros (seen & [Hseen _] & H). rewrite Hraw in Hseen. injection Hseen as <-.
      by apply Hwrite.
    - intros H. exists raw. split; first done. by apply Hwrite.
  Qed.

  Lemma temporary_at make transform prefix w obj ready raw answer copied final :
    effect_at make w (Returned obj) ready ->
    string_view (strings m) ready obj raw ->
    effect_at (put (writer m) (Some obj) (transform raw) prefix) ready answer copied ->
    (forall after, release m obj (pending answer) copied after <-> after = final) ->
    effect_at (temporary m make transform prefix) w answer final.
  Proof.
    intros Hmake Hraw Hwrite Hdrop.
    apply (chain_success_at _ _ _ _ _ _ _ Hmake).
    apply (cleanup_at _ _ _ _ _ copied); last done.
    by eapply existing_at; eauto.
  Qed.

  Lemma failed_at make transform prefix w e final :
    effect_at make w (Raised e) final ->
    effect_at (temporary m make transform prefix) w (Raised e) final.
  Proof. apply chain_error_at. Qed.
End Unicode.
