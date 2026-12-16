From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Errors.
From SnakeEyes.CAPI Require Import Binary CString Errors.
From SnakeEyes.CPython Require Import Fields DiagnosticCall.

Section Literal.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : error_model W O E.
  Variable runtime inner : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable cls : O.
  Variable cell h msg : loc.
  Variable bytes : list Z.
  Local Notation valid := (λ w, class_valid (exceptions model) w cls).
  Local Notation symbol := (error_symbol cell h).

  (* Move the class and literal out of the runtime just for this call.
     Reassembly is valid in the post-callback world, with any indicator. *)
  Definition literal_access :=
    (□ ∀ w, runtime w None -∗
      ⌜valid w⌝ ∗ symbol ∗ receiver h cls ∗ cstring msg bytes ∗ inner w None ∗
      (∀ after err, symbol -∗ receiver h cls -∗ cstring msg bytes -∗
        inner after err -∗ runtime after err))%I.

  Variable step : W -> E -> W -> Prop.

  Definition literal_effect :=
    ∀ w err after, valid w -> set_string model cls bytes w err after -> step w err after.

  Lemma wp_literal_set api w :
    literal_effect -> literal_access -∗ set_string_spec model inner receiver api -∗
    runtime w None -∗ WP call_pair api h msg {{ _, raised_post runtime (step w) }}.
  Proof.
    iIntros (Hstep) "#Haccess #Hset Hw".
    iDestruct ("Haccess" with "Hw") as "(%Hvalid & Hsym & Hcls & Hmsg & Hw & Hclose)".
    iPoseProof ("Hset" $! h msg cls bytes w with "[] Hcls Hmsg Hw") as "Hrun"; first done.
    iApply (wp_wand with "Hrun"). iIntros (v) "(Hcls & Hmsg & H)".
    iDestruct "H" as (err after Hset) "Hw".
    iExists err, after. iSplit; first by iPureIntro; apply Hstep.
    by iApply ("Hclose" with "Hsym Hcls Hmsg Hw").
  Qed.

  Lemma literal_loan w :
    literal_access -∗ runtime w None -∗ symbol ∗ cstring msg bytes ∗
      (symbol -∗ cstring msg bytes -∗ runtime w None).
  Proof.
    iIntros "#Haccess Hw".
    iDestruct ("Haccess" with "Hw") as "(_ & Hsym & Hcls & Hmsg & Hw & Hclose)".
    iFrame "Hsym Hmsg". iIntros "Hsym Hmsg".
    by iApply ("Hclose" with "Hsym Hcls Hmsg Hw").
  Qed.

  Lemma wp_literal_report api w :
    literal_effect -> literal_access -∗ set_string_spec model inner receiver api -∗
    runtime w None -∗
    WP Call (Val api) [(use{PtrOp} (Val cell))%E; AddrOf (Val msg)]
      {{ _, raised_post runtime (step w) }}.
  Proof.
    iIntros (Hstep) "#Haccess #Hset Hw".
    iDestruct (literal_loan with "Haccess Hw") as "(Hsym & Hmsg & Hclose)".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_error_symbol cell h) as "#Hread".
    iApply ("Hread" with "Hsym"). iIntros "Hsym".
    rewrite /AddrOf. iApply @wp_value.
    by iApply (wp_literal_set with "Haccess Hset (Hclose Hsym Hmsg)").
  Qed.
End Literal.
