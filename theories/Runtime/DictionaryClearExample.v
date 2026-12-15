From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Indexed Collections
  SequenceStorage DictWalk DictStorage ContainerAllocation DictFactory ProjectedList
  DictProjection DictionaryClear DictionaryRefill KeywordExample DictProjectionExample.

(* Clearing the source drops four references. Releasing the first
   value triggers resurrection. The second key sees the refill. *)
Definition reacts (x : nat) := Nat.eqb x 12 || Nat.eqb x 11.
Definition response := step 14 reacts.
Definition retiring := action response.
Definition restored := put_dictionary initial 14 KeywordExample.header [Some (12,12)].
Definition projected := install restored (Allocate 19 6 (Elements ListPayload [12])).
Definition blocked := DictProjection.model occupied (list_method occupied override).

Lemma release_trace :
  cell_refs cells = [10;12;11;14] /\
  clear response 14 initial = restored /\
  stored_entries restored 14 = Some [(12,12)] /\
  clear response 14 (put_dictionary initial 14 KeywordExample.header []) =
    put_dictionary initial 14 KeywordExample.header [].
Proof. vm_compute. by repeat split. Qed.

Lemma on_return last :
  trace retiring 14 initial last <-> last = restored.
Proof. exact (trace_exact response 14 initial last [(10,12);(11,14)] eq_refl). Qed.

Lemma keys_at :
  effect_at (collect_call routes (Project Mapping Keys) 14) restored
    (Returned 19) projected.
Proof. exact (mapping_at space (list_method space override) Keys restored 14 eq_refl). Qed.

Lemma payload :
  storage_contents ListPayload (sequence_part projected) 19 = Some [12] /\
  stored_entries projected 14 = Some [(12,12)].
Proof. by split. Qed.

Lemma blocked_at :
  effect_at (collect_call blocked (Project Mapping Keys) 14) restored
    (Raised 15) restored.
Proof. exact (mapping_at occupied (list_method occupied override) Keys restored 14 eq_refl). Qed.
