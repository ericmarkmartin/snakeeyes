From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import ParseUnits PathGraph PathCodec PathTuple.
From SnakeEyes.Iris Require Import Contract Ownership GraphEdit GraphPins ParseUnits
  ParseConverters TupleLoans PathTuple PathLoans.
From SnakeEyes.CAPI Require Import BindingScope AsciiConversion PathConversion
  ParseUnits ParseConverters.

(* An implementation may expose a tuple's item loans in its internal
   proof. Callers still use the regular parser and converter contracts
   on the same C entry point. *)
Section Paths.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable receive own : loc -> nat -> iProp Σ.
  Local Notation state := (edit_state γ PathGraph.heap η).
  Local Notation input := (path_input receive).
  Definition packed h t := (input h t ∗ items γ t)%I.
  Local Notation slot := (λ argument, path_slot model state argument NULL_loc
    saved (strong own) cleared converter_binding).

  Definition internal n api :=
    tuple_api units state packed (slot packed) converter_args n api.

  Theorem expose_parser n api :
    (∀ p t, receive p t -∗ root γ t) ->
    internal n api -∗ parse_paths args model state receive own n api.
  Proof.
    intros Hroot. iIntros "H".
    iApply (expose_in_place state input packed (slot input) (slot packed) name
      (parse units) (λ _ _, profile units n) (unit_entry converter_args api)
      with "[] [] H").
    - apply caesium_scope.
    - iApply (supply_pins γ PathGraph.heap η input children reachable).
      iIntros (p t) "[_ Hroot]". by iApply Hroot.
    - iApply adapt_paths.
  Qed.
End Paths.
