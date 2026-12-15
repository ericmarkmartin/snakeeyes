From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result ParseUnits.
From SnakeEyes.Iris Require Import Contract ParseUnits.
From SnakeEyes.CAPI Require Import Binding CString AsciiConversion ParseArgs.

(* The same logical parser can serve different ABI argument layouts.
   Each unit contributes a list of pointers in the variadic tail. *)
Definition unit_call {D} (spread : D -> list loc) (api : loc)
    (a : loc * input * list D) :=
  parse_call supplied api (a.1.1,a.1.2,tt,flat_map spread a.2).

Section Parse.
  Context `{!refinedcG Σ} {W O A Y E D : Type}.
  Variable model : unit_model W O A Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable spread : D -> list loc.

  Definition unit_entry api : binding Σ (loc * input * list D) (answer Y E) :=
    caesium_binding (unit_call spread api) (λ v r,
      val_to_Z v i32 = Some (encode_result (λ _, 1%Z) 0%Z (outcome r)).1).

  Definition tuple_api n api :=
    tuple_spec model runtime receiver slot name n (unit_entry api).
End Parse.
