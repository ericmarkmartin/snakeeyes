From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Effects ExtendLaw ScopedCall.

Section Agreement.
  Context {W A B E : Type}.
  Variables retire drop : A -> option E -> W -> W -> Prop.

  Lemma cleanup_iff (first second : effect W B E) x s out t :
    (∀ w r u,first w r u ↔ second w r u) ->
    (∀ err w u,retire x err w u ↔ drop x err w u) ->
    cleanup retire x first s out t ↔ cleanup drop x second s out t.
  Proof.
    intros Hcall Hdrop. split; intros (u & Ha & Hd); exists u; split.
    - by apply Hcall.
    - by apply Hdrop.
    - by apply Hcall.
    - by apply Hdrop.
  Qed.

  Lemma scoped_iff (acquire start : effect W A E) (use call : A -> effect W B E) s out t :
    (∀ w r u,acquire w r u ↔ start w r u) ->
    (∀ x w r u,use x w r u ↔ call x w r u) ->
    (∀ x err w u,retire x err w u ↔ drop x err w u) ->
    scoped acquire use retire s out t ↔ scoped start call drop s out t.
  Proof.
    intros Hmake Hcall Hdrop. apply chain_iff; first done.
    intros x w r u. apply cleanup_iff; [apply Hcall|apply Hdrop].
  Qed.
End Agreement.
