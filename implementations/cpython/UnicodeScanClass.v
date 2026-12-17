From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import UnicodeUnit UnicodeClass UnicodeMaximum
  UnicodeJoinText FromWideWord FromWideClass UnicodeUnitPeak.

Local Open Scope Z_scope.

Inductive us_format := Scan16 | Scan32.

Definition us_width w := match w with Scan16 => ShortWidth | Scan32 => LongWidth end.
Definition us_ceiling w := match w with Scan16 => CompactBMP | Scan32 => CompactWide end.
Definition us_last_mask w := match w with Scan16 => 4294967040 | Scan32 => 4294901760 end.

Definition us_mask c :=
  match c with
  | CompactASCII => 4294967168
  | CompactLatin => 4294967040
  | _ => 4294901760
  end.

Definition us_next c :=
  match c with
  | CompactASCII => CompactLatin
  | CompactLatin => CompactBMP
  | _ => CompactWide
  end.

Definition us_rank c : nat :=
  match c with CompactASCII => 3 | CompactLatin => 2 | CompactBMP => 1 | CompactWide => 0 end.

(* The original answer is the least storage class that contains
   both the current lower bound and every unprocessed character.
   Retrying a block raises the bound without consuming the block. *)
Record us_progress w c target s := {
  usp_active : class_limit c < class_limit (us_ceiling w);
  usp_target : class_limit c ≤ class_limit target ≤ class_limit (us_ceiling w);
  usp_fits : uj_fits target s;
  usp_minimum : ∀ k, class_limit c ≤ class_limit k -> uj_fits k s ->
    class_limit target ≤ class_limit k
}.

Lemma us_weaken c k s : class_limit c ≤ class_limit k -> uj_fits c s -> uj_fits k s.
Proof.
  intros H Hfit. eapply Forall_impl; [exact Hfit|]. intros x [Hx Hy]. simpl. lia.
Qed.

Lemma us_initial w s :
  uu_native (us_width w) s -> us_progress w CompactASCII (fw_class s) s.
Proof.
  intros Hvalid. constructor.
  - by destruct w.
  - have Hbound := uu_limit_fits _ _ Hvalid.
    destruct w, (fw_class s); try done.
    all: exfalso; vm_compute in Hbound; intuition easy.
  - exact (uu_class_fits _ (proj1 Hvalid)).
  - intros k _ Hfits.
    have Hpeak : wide_peak s ≤ class_limit k.
    { apply uu_peak_le; first by destruct k.
      eapply Forall_impl; [exact Hfits|]. intros x [Hx Hy]. simpl. lia. }
    rewrite /fw_class /storage_for. destruct k; repeat case_decide; simpl in *; lia.
Qed.

Lemma us_advance w c target block rest :
  us_progress w c target (block ++ rest) -> uj_fits c block -> us_progress w c target rest.
Proof.
  intros [Hactive Htarget Hfits Hmin] Hblock. apply Forall_app in Hfits as [_ Hfits].
  constructor; try done. intros k Hle Htail. apply Hmin; first done.
  apply Forall_app. split; [by eapply us_weaken|done].
Qed.

Lemma us_raise w c target s :
  us_progress w c target s -> ¬uj_fits c s ->
  (us_mask c = us_last_mask w -> class_limit target = class_limit (us_ceiling w)) ∧
  (us_mask c ≠ us_last_mask w -> (us_rank (us_next c) < us_rank c)%nat ∧
    us_progress w (us_next c) target s).
Proof.
  intros [Hactive Htarget Hfits Hmin] Hhit.
  have Hstrict : class_limit c < class_limit target.
  { destruct (decide (class_limit target ≤ class_limit c)) as [Hle|?]; last lia.
    exfalso. apply Hhit. by eapply us_weaken. }
  have Hnext : class_limit c < class_limit (us_next c) ≤ class_limit target.
  { destruct c, target; simpl in *; lia. }
  split.
  - intros Heq. destruct w, c; simpl in *; lia.
  - intros Hneq. split.
    + destruct w, c; simpl in *; lia.
    + constructor; try done.
      * destruct w, c; simpl in *; lia.
      * lia.
      * intros k Hle. apply Hmin. lia.
Qed.

Lemma us_finished w c target :
  us_progress w c target [] -> class_limit c = class_limit target.
Proof. intros [_ Htarget _ Hmin]. have := Hmin c ltac:(lia) ltac:(constructor). lia. Qed.
