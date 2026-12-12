(* Effective type slots at the instant of the check. Next and AsyncNext
   exclude the runtime's "not implemented" stub. *)
Inductive capability :=
| CallSlot | SequenceItem | MappingSubscript | DictFamily
| IndexSlot | IntSlot | FloatSlot | ComplexFamily
| NextSlot | AsyncNextSlot | GetBufferSlot.

Inductive protocol_check :=
| CheckCallable | CheckSequence | CheckMapping | CheckNumber
| CheckIndex | CheckIterator | CheckAsyncIterator | CheckBuffer.

(* CPython 3.13's structural tests inspect the type without invoking it.
   Sequence and mapping are independent, and may both be true. *)
Definition supports (check : protocol_check) (has : capability -> bool) : bool :=
  match check with
  | CheckCallable => has CallSlot
  | CheckSequence => andb (negb (has DictFamily)) (has SequenceItem)
  | CheckMapping => has MappingSubscript
  | CheckNumber => orb (has IndexSlot) (orb (has IntSlot) (orb (has FloatSlot) (has ComplexFamily)))
  | CheckIndex => has IndexSlot
  | CheckIterator => has NextSlot
  | CheckAsyncIterator => has AsyncNextSlot
  | CheckBuffer => has GetBufferSlot
  end.

Lemma index_is_numeric has :
  supports CheckIndex has = true -> supports CheckNumber has = true.
Proof. simpl. intros H. rewrite H. reflexivity. Qed.
