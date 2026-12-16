From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Ledger CacheLedger
  HookBody HookLedger ScopedCall.

(* Python/_warnings.c resolves _showwarnmsg by first importing
   "warnings" through the current frame. This path assumes Python
   display is selected. ImportError fallback, interpreter shutdown
   and a missing optional attribute are separate warning-policy cases. *)
Section Show.
  Context {W O E : Type}.
  Variable p : profile W O E.
  Variable lookup : O -> effect W O E.
  Variable display : O -> effect W unit E.

  Definition show key :=
    scoped (scoped (import_name p key) lookup (release p)) display (release p).
End Show.

Section Ledger.
  Context {S : Type} `{Countable Id}.
  Local Notation W := (S * gmultiset Id)%type.
  Local Notation none := (λ _ : unit,@None Id).
  Variable p : profile S Id Id.
  Variable q : profile W Id Id.

  Lemma track_show lookup display get call key :
    links p q ->
    (∀ x,tracks ∅ (issued_roots Some) (lookup x) (get x)) ->
    (∀ x,tracks ∅ (issued_roots none) (display x) (call x)) ->
    tracks ∅ (issued_roots none) (show p lookup display key) (show q get call key).
  Proof.
    intros Hp Hg Hc.
    apply track_scoped_call; [exact (dispose _ _ Hp)| |exact Hc].
    apply track_scoped_call; [exact (dispose _ _ Hp)|exact (track_name _ _ Hp key)|exact Hg].
  Qed.
End Ledger.
