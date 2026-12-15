From caesium Require Import proofmode.

(* A caller-supplied buffer, including the terminator. Decoding belongs
   to the called API. The runtime sees octets independent of C provenance. *)
Definition cstring_fraction `{!refinedcG Σ} (p : loc) (q : Qp) (octets : list Z) : iProp Σ :=
  (∃ bytes : list byte, ⌜p.2 <> 0 /\ byte_val <$> bytes = octets /\ byte0 ∉ bytes⌝ ∗
    p ↦{q} ((fun b => MByte b None) <$> (bytes ++ [byte0])))%I.

Definition cstring `{!refinedcG Σ} (p : loc) (octets : list Z) : iProp Σ :=
  cstring_fraction p 1 octets.

Definition optional_cstring_fraction `{!refinedcG Σ} (p : loc * Qp) (name : option (list Z)) : iProp Σ :=
  match name with
  | None => ⌜p.1 = NULL_loc⌝%I
  | Some data => cstring_fraction p.1 p.2 data
  end.

(* Sized byte strings can contain NUL bytes and need no terminator. *)
Definition byte_buffer `{!refinedcG Σ} (p : loc) (octets : list Z) : iProp Σ :=
  (∃ bytes : list byte, ⌜p.2 <> 0 /\ byte_val <$> bytes = octets⌝ ∗
    p ↦ ((fun b => MByte b None) <$> bytes))%I.

Definition optional_cstring `{!refinedcG Σ} (p : loc) (text : option (list Z)) : iProp Σ :=
  match text with None => ⌜p = NULL_loc⌝%I | Some bytes => cstring p bytes end.

(* Some returned buffers have a terminator and may also contain internal
   NULs. The caller must return the read fraction to recover the resource
   needed to resume execution of the runtime. *)
Definition terminated_loan `{!refinedcG Σ} (restore : iProp Σ)
    (admissible : list byte -> Prop) (octets : list Z) (v : val) : iProp Σ :=
  (∃ (ptr : loc) (bytes : list byte) (q : Qp),
    ⌜val_to_loc v = Some ptr /\ ptr.2 <> 0 /\ (q < 1)%Qp /\
      byte_val <$> bytes = octets /\ admissible bytes⌝ ∗
    let data := (fun b => MByte b None) <$> (bytes ++ [byte0]) in
    ptr ↦{q} data ∗ (ptr ↦{q} data -∗ restore))%I.
