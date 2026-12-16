From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text FormatSyntax FormatFields UnicodeFormat.
From SnakeEyes.Iris Require Import Contract Bind Writer WriterLink UnicodeSteps Adoption.
From SnakeEyes.CAPI Require Import Binding Reference FormatArgs FormatReader FormatUnpack UnicodeLink.

Section Dispatch.
  Context `{!refinedcG Σ} {W O R E : Type}.
  Variable m : model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver unicode owned : loc -> O -> iProp Σ.
  Variable access : O -> iProp Σ.
  Variable private damaged : R -> text -> iProp Σ.
  Variable ops : operations Σ R loc loc O E.
  Local Notation hold := (held pointer_value owned).
  Definition live (P : loc -> O -> iProp Σ) h x := live_argument P h (Some x).
  Definition numeric size k n := permission receiver unicode (Number size k n).
  Definition instructions := rules m runtime hold access private damaged
    (live receiver) (live unicode) storage ops.

  (* The decoder cannot fail on a typed call. The fallback is never
     taken on the domain of the contract. *)
  Definition dispatch t :=
    match unpack t with
    | Some p => code m (live unicode) ops p
    | None => λ _, bad_point ops
    end.

  Lemma resources (p : piece O) :
    loan receiver unicode p =
      UnicodeSteps.loan (live receiver) (live unicode) storage numeric p.
  Proof. by destruct p as [| |f []]. Qed.

  (* Proofs about a non-null object suffice to select the very same
     branch as the executable pointer test. No access to the fallback
     pointer is required in that branch. *)
  Lemma pointer_choice (p : piece O) :
    loan receiver unicode p -∗
    ⌜select p = selected p⌝ ∗ loan receiver unicode p.
  Proof.
    iIntros "Hp". destruct p as [| |f [| | | | |k [x|] s|]]; try by iFrame.
    - iDestruct "Hp" as "[%H H]". have Hnz : x.1 ≠ NULL_loc by intros He; rewrite He in H.
      iSplit; last by iFrame.
      iPureIntro. rewrite /select /compact /nullable /choose decide_False //.
    - destruct s as [s|]; last by iDestruct "Hp" as "[]".
      iFrame. iPureIntro. rewrite /select /compact /nullable /choose decide_True //.
  Qed.

  Theorem dispatch_spec :
    instructions -∗ step_rules runtime private damaged (action m)
      (loan receiver unicode) erase dispatch.
  Proof.
    iIntros "#H !>" (p).
    iPoseProof (dispatch_rule m runtime hold access private damaged (live receiver)
      (live unicode) storage numeric ops p with "H") as "#Hstep".
    iIntros "!>" (r prefix w) "Hp Hr Hw".
    iDestruct (pointer_choice with "Hp") as "[%He Hp]".
    rewrite /dispatch unpack_plan He (resources p).
    by iApply ("Hstep" with "Hp Hr Hw").
  Qed.

  Theorem assemble svc :
    Writer.spec (writer m) runtime hold private damaged svc -∗ instructions -∗
    obligations m runtime receiver unicode owned hold private damaged svc
      dispatch (hand_out pointer_value owned).
  Proof.
    iIntros "Hsvc Hops". iFrame. iSplit; first by iApply (dispatch_spec with "Hops").
    iApply (export_result runtime pointer_value owned (val_of_loc NULL_loc)).
    by rewrite /pointer_value val_to_of_loc.
  Qed.
End Dispatch.
