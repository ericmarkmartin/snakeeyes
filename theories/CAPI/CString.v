From caesium Require Import proofmode.

(* A caller-supplied buffer, including the terminator. Decoding belongs
   to the called API. The runtime sees octets independent of C provenance. *)
Definition cstring `{!refinedcG Σ} (p : loc) (octets : list Z) : iProp Σ :=
  (∃ bytes : list byte, ⌜p.2 <> 0 /\ byte_val <$> bytes = octets /\ byte0 ∉ bytes⌝ ∗
    p ↦ ((fun b => MByte b None) <$> (bytes ++ [byte0])))%I.

(* Sized byte strings can contain NUL bytes and need no terminator. *)
Definition byte_buffer `{!refinedcG Σ} (p : loc) (octets : list Z) : iProp Σ :=
  (∃ bytes : list byte, ⌜p.2 <> 0 /\ byte_val <$> bytes = octets⌝ ∗
    p ↦ ((fun b => MByte b None) <$> bytes))%I.

Definition optional_cstring `{!refinedcG Σ} (p : loc) (text : option (list Z)) : iProp Σ :=
  match text with None => ⌜p = NULL_loc⌝%I | Some bytes => cstring p bytes end.
