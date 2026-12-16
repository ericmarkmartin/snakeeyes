From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Integral IndexedInteger OverflowCell.
From SnakeEyes.Iris Require Import Contract OutputCell.
From SnakeEyes.CAPI Require Import Binary Integral OutputCell.

Section Overflow.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : indexed_integer W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Local Notation observed := (stored_int i32).
  Local Notation writable := (writable_int i32).
  Local Notation pair := (@overflow_pair E).

  Definition monitored_entry api := separate_scalar i64 pair (call_pair api).

  Definition monitored_spec access api :=
    cell_spec runtime receiver writable observed (convert m access) (monitored_entry api).

  Definition monitored_post access p slot x w v : iProp Σ :=
    (∃ out, ⌜val_to_Z v i64 = Some (pair out).1⌝ ∗
      cell_post runtime receiver observed (convert m access) p slot x w out)%I.

  (* A callback can have an alias of a particular cell. In that case
     the caller needs the contract at this address and receiver only. *)
  Definition monitored_at access api p slot x w : iProp Σ :=
    (receiver p x -∗ writable slot -∗ runtime w None -∗
      WP call_pair api p slot {{ monitored_post access p slot x w }})%I.

  Lemma specialize_cell access api p slot x w :
    monitored_spec access api -∗ monitored_at access api p slot x w.
  Proof. iIntros "#Hapi Hp Hs Hw". by iApply ("Hapi" with "Hp Hs Hw"). Qed.

  Theorem isolated_spec_equiv api :
    monitored_spec isolated api ⊣⊢ overflow_spec (indexed_model m) runtime receiver api.
  Proof.
    rewrite overflow_spec_equiv. apply (scalar_cell_equiv runtime receiver i64 i32 pair
      (call_pair api) (convert m isolated) (extract (indexed_model m) CheckedSigned)).
    intros x w out flag after. rewrite isolated_exact. by destruct out.
  Qed.

  Lemma wp_safe_output access api p slot x w :
    safe_output m access x w ->
    monitored_at access api p slot x w -∗ receiver p x -∗ writable slot -∗ runtime w None -∗
    WP call_pair api p slot {{ overflow_post (indexed_model m) runtime receiver p slot x w }}.
  Proof.
    iIntros (Hsafe) "Hcall Hp Hs Hw". iApply (wp_wand with "(Hcall Hp Hs Hw)").
    iIntros (v) "H". iDestruct "H" as (out Hv flag after Hstep) "(Hp & Hs & Hw)".
    have Hget := forget_cell m access x w out flag after Hstep.
    have Hflag := proj1 (safe_iff m access x w) Hsafe out flag after Hstep.
    subst flag. iDestruct "Hs" as (value Hvalue) "Hs". iFrame "Hp".
    iExists out, after, value. iSplit; first done. destruct out as [n|e]; last by iFrame.
    change (val_to_Z value i32 = Some (report_overflow (max_int i64) n).2) in Hvalue.
    rewrite /overflow_pair /= in Hv. simpl.
    destruct (report_overflow (max_int i64) n) as [num sign]. by iFrame.
  Qed.

  Lemma wp_monitored_known access api p slot x w out flag after :
    (forall r z last, convert m access x w r z last -> r = out /\ z = flag /\ last = after) ->
    monitored_at access api p slot x w -∗ receiver p x -∗ writable slot -∗ runtime w None -∗
    WP call_pair api p slot {{ v, ⌜val_to_Z v i64 = Some (pair out).1⌝ ∗
      receiver p x ∗ observed slot flag ∗ runtime after (pending_error out) }}.
  Proof.
    iIntros (Hknown) "Hcall Hp Hs Hw". iApply (wp_wand with "(Hcall Hp Hs Hw)").
    iIntros (v) "H". iDestruct "H" as (r Hv value last Hstep) "(Hp & Hs & Hw)".
    destruct (Hknown r value last Hstep) as (-> & -> & ->). by iFrame.
  Qed.
End Overflow.
