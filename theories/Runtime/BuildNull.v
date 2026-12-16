From Stdlib Require Import ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace BuildValue BuilderProfile
  SequenceStorage ObjectBuild.

Definition pending_or_system {Id} (system : Id) (saved : option Id) :=
  match saved with Some e => e | None => system end.

(* The ordinary null-input contract receives the old indicator. For
   this policy a null input only changes the indicator when it was clear. *)
Theorem null_exact `{Countable Id} (policy : builder_profile Id)
    empty none system saved (w : sequence_world Id) :
  effect_at (null_input (model policy empty none system) saved) w
    (Raised (pending_or_system system saved)) w.
Proof.
  destruct saved; first done. intros out after. split.
  - intros (e & -> & He & ->). by rewrite He.
  - intros [-> ->]. by exists system.
Qed.
