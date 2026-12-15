From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods MethodProbe.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import MethodCall.

Definition method_unbound {Id} (t : method_target Id) :=
  if leading_argument t is Some _ then true else false.

Definition recorded_target {Id} (x : Id) (t : method_target Id) :=
  leading_argument t = if method_unbound t then Some x else None.

Definition method_test {Id} (t : method_target Id) := i2v (bool_to_Z (method_unbound t)) i32.

Definition lookup_exception {Id E} (out : option (api_result (method_target Id) E)) :=
  match out with Some (Raised e) => Some e | _ => None end.

Definition lookup_method (api p name unbound : loc) :=
  Call (Val api) [Val p; Val name; Val unbound].

Section Lookup.
  Context {W A E : Type} `{Countable Id}.
  Variable model : method_model W Id A E.
  Variable key : list Z.

  (* A missing method leaves the indicator clear. A failed getter
     returns the same NULL but carries a pending exception. *)
  Definition lookup_step x w (out : option (api_result (method_target Id) E)) after :=
    match find_special (method_attrs model) key w x with
    | None => out = None /\ after = w
    | Some d => exists first, out = Some first /\ prepare_target model d x w first after
    end.

  Lemma resume_lookup {R} (ready : Id -> method_target Id -> effect W R E)
      (failed : Id -> option E -> effect W R E) x w outcome mid out after :
    lookup_step x w outcome mid ->
    (match outcome with
     | None => failed x None
     | Some (Raised e) => failed x (Some e)
     | Some (Returned t) => ready x t
     end) mid out after ->
    probe_method model key ready failed x w out after.
  Proof.
    rewrite /lookup_step /probe_method. destruct (find_special _ _ _ _) as [d|].
    - intros (first & -> & Hstep) Hrest. exists first, mid. split; first done.
      by destruct first.
    - by intros [-> ->].
  Qed.

  Context `{!refinedcG Σ}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable target_owned : loc -> method_target Id -> iProp Σ.

  Definition lookup_value x (u : loc) (out : option (api_result (method_target Id) E)) v : iProp Σ :=
    match out with
    | Some (Returned t) =>
        (∃ fn, ⌜v = val_of_loc fn⌝ ∗ ⌜recorded_target x t⌝ ∗
          ⌜has_layout_loc u (it_layout i32)⌝ ∗ u ↦ method_test t ∗ target_owned fn t)%I
    | _ => (⌜v = val_of_loc NULL_loc⌝ ∗ u ↦|it_layout i32|)%I
    end.

  Definition method_lookup_post p x w u v : iProp Σ :=
    (∃ out after, ⌜lookup_step x w out after⌝ ∗ lookup_value x u out v ∗
       receiver p x ∗ runtime after (lookup_exception out))%I.

  Definition method_lookup_spec api name : iProp Σ :=
    (□ ∀ p x w u, receiver p x -∗ runtime w None -∗ u ↦|it_layout i32| -∗
       WP lookup_method api p name u {{ method_lookup_post p x w u }})%I.

  Definition answer_value (out : api_result Id E) v : iProp Σ :=
    match out with
    | Returned obj =>
        (∃ r, ⌜v = val_of_loc r⌝ ∗ loc_in_bounds r 0 ∗ owned r obj)%I
    | Raised _ => ⌜v = val_of_loc NULL_loc⌝%I
    end.

  Definition invoke_empty_spec calls : iProp Σ :=
    (□ ∀ p x w fn t, ⌜recorded_target x t⌝ -∗
       receiver p x -∗ target_owned fn t -∗ runtime w None -∗
       WP call_method calls (method_unbound t) fn p
         {{ v, ∃ out after, ⌜invoke_target model [] t w out after⌝ ∗
            answer_value out v ∗ receiver p x ∗ target_owned fn t ∗ runtime after (pending out) }})%I.

  Definition drop_target_spec dec : iProp Σ :=
    (□ ∀ fn t w err, target_owned fn t -∗ runtime w err -∗
      WP call_ptr dec fn {{ _, ∃ after,
        ⌜drop_target model t err w after⌝ ∗ runtime after err }})%I.
End Lookup.
