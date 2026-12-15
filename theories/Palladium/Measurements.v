From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length Callbacks Scalars Tactics.
From Stdlib Require Import Lia.

(* Both measurements use x. The callback is passed y, the copied alias.
   Register 0 holds the new length and register 1 the saved length. *)
Definition measure_twice {F} (f : F) tail :=
  Copy 0 (BindLength 1 (Call f 0 (BindLength 1 tail))).

Definition classify_length :=
  Copy 0 (Call Reconfigure 0 (BindLength 1 (IfZero 0 (ReturnConstant (-1)%Z) (ReturnScalar 0)))).

Definition classified {Id} (limit : Z) (fault : Id) (out : outcome Id) :=
  match out with
  | Returned z => (z = -1 ∨ 0 < z <= limit)%Z
  | Raised e => e = fault
  end.

Section Measurements.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation model := (sequence_model limit fault).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation check := (typed_regs model γ δ objects aux).
  Local Notation env := (environment Σ (sequence_state Id) Id).
  Implicit Types (x : Id) (w : sequence_state Id) (header : sequence_header Id)
    (family : array_kind) (items : list Id) (Γ : env).
  Local Notation direct := (Some StoredLength).
  Local Notation start := (initial γ η).
  Local Notation both := (aliases γ η).
  Implicit Types (zs : list Z) (φ : outcome Id -> Prop).

  Lemma measure_append x header items zs tail φ :
    (Z.of_nat (length (items ++ [x])) <= limit)%Z ->
    check (both x header ListPayload (items ++ [x]) direct)
      (Z.of_nat (length (items ++ [x])) :: Z.of_nat (length items) :: zs) tail (observed φ) ->
    check (start x header ListPayload items direct) zs
      (measure_twice AppendSelf tail) (observed φ).
  Proof.
    intros Hbound Htail. palladium_step.
    eapply bind_known; [reflexivity|rewrite length_app in Hbound; lia|].
    palladium_call (append_operation limit).
    eapply bind_known; [reflexivity|exact Hbound|exact Htail].
  Qed.

  Lemma measure_override x header items zs tail φ n :
    (Z.of_nat (length items) <= limit)%Z -> (Z.of_nat n <= limit)%Z ->
    check (both x header TuplePayload items (Some (Override n)))
      (Z.of_nat n :: Z.of_nat (length items) :: zs) tail (observed φ) ->
    check (start x header TuplePayload items direct) zs
      (measure_twice (Install (Override n)) tail) (observed φ).
  Proof.
    intros Hbefore Hafter Htail. palladium_step.
    eapply bind_known; [reflexivity|exact Hbefore|].
    palladium_call slot_operation. { apply install_effective. }
    eapply bind_known; [reflexivity|exact Hafter|exact Htail].
  Qed.

  Lemma classify_unknown x header items zs :
    check (start x header TuplePayload items direct) zs classify_length (observed (classified limit fault)).
  Proof.
    palladium_step. palladium_call slot_operation. { apply reconfigure_slots. }
    eapply bind_unknown; [reflexivity|done|]. intros z Hz.
    palladium_step.
    - palladium_step. iIntros (w) "_". iPureIntro. by left.
    - palladium_step. iIntros (w) "_". iPureIntro. right. lia.
  Qed.
End Measurements.
