From stdpp Require Import gmap.
From SnakeEyes.Palladium Require Import Language Binding Sequences Identity
  CallbackRefinement CallbackScript ImplementedCalls.

(* Select a tighter proof when the absence of a late check is known.
   This changes the static specification only. *)
Definition body_label policy f :=
  match policy with DirectReturn => ApplyHook f | CheckAfter => MayRaiseAfter f end.

Definition dispatch_labels policy f :=
  match f with MayRaiseAfter k => body_label policy k | _ => f end.

Section Hooks.
  Context `{Countable Id, EqDecision Name}.
  Variable limit : Z.
  Variable fault : Id.
  Variable arg : Name.
  Variable receivers : duo Id.
  Local Notation model := (paired_model limit fault receivers).
  Local Notation primitive := (sequence_model limit fault).
  Local Notation run policy f := (script_action primitive arg (callback_calls policy f)).

  Lemma label_body_exact policy f x w r after :
    run policy f x w r after <-> invoke_callback model (body_label policy f) x w r after.
  Proof.
    rewrite callback_body_exact. by destruct policy.
  Qed.

  Lemma label_body_sound policy f :
    implements_action (invoke_callback model (body_label policy f)) (run policy f).
  Proof.
    intros x w (r & after & Hstep). split.
    - exists r, after. by apply label_body_exact.
    - intros out final. by apply label_body_exact.
  Qed.

  Theorem resolve_dispatch policy :
    realizes_labels model (dispatch_labels policy)
      (dispatch_callbacks limit fault arg receivers policy).
  Proof.
    intros [f|s|op|f|op]; try apply implements_refl. apply label_body_sound.
  Qed.

  (* A concrete label set can consist entirely of user-defined
     functions. The client syntax carries no primitive effect labels. *)
  Context {G : Type}.
  Variable table : G -> completion * hook.
  Definition table_label g := body_label (table g).1 (table g).2.
  Definition table_body g := run (table g).1 (table g).2.

  Theorem resolve_table : realizes_labels model table_label table_body.
  Proof. intros g. by apply label_body_sound. Qed.
End Hooks.
