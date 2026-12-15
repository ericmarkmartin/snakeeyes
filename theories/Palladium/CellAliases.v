From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.Palladium Require Import Sequences Analysis ListEdits Identity.

(* Store a sparse list of (payload index, frame offset) pairs. The
   offset is counted from the oldest local. It remains stable as new
   locals arrive. On a later read we consult the current descriptor at
   that offset, including refinements from intervening identity tests. *)
Definition cell_map := list (nat * nat).
Definition cell_memory := duo cell_map.
Definition empty_memory : cell_memory := ([],[]).
Definition receiver_offset s := match s with First => 1 | Second => 0 end.

Definition reload (cells : cell_map) n (hs : list hint) :=
  match list_find (λ p, p.1 = Z.to_nat n) cells with
  | Some (_,(_,k)) => default (fresh_hint hs) (hs !! (length hs - S k))
  | None => fresh_hint hs
  end.

Definition set_cell (cells : cell_map) i k : cell_map :=
  (i,k) :: filter (λ p, p.1 ≠ i) cells.

Definition save_read (mem : cell_memory) s n (hs : list hint) :=
  change_one s (set_cell (pick mem s) (Z.to_nat n) (length hs)) mem.

Definition append_mark count (cells : cell_map) k : cell_map :=
  match count with Some i => (i,k)::cells | None => cells end.

Definition shift i (p : nat * nat) :=
  ((if Nat.ltb p.1 i then p.1 else S p.1),p.2).
Definition insert_mark i (cells : cell_map) k : cell_map := (i,k)::(shift i <$> cells).

Definition insert_offset (size : nat) n :=
  let z := Z.of_nat size in
  Z.to_nat (if Z.ltb n 0 then Z.max 0 (n + z) else Z.min z n).

Definition reverse_mark size (p : nat * nat) := (size - S p.1,p.2).

Definition edited_cells count (op : list_edit side) (cells : cell_map) : cell_map :=
  match op with
  | AppendFrom a => append_mark count cells (receiver_offset a)
  | InsertFrom n a =>
      match count with
      | Some size => insert_mark (insert_offset size n) cells (receiver_offset a)
      | None => if Z.eqb n 0 then insert_mark 0 cells (receiver_offset a) else []
      end
  | ReplaceFrom n a => set_cell cells (Z.to_nat n) (receiver_offset a)
  | ReverseAll =>
      match count with Some size => reverse_mark size <$> cells | None => [] end
  end.

Definition edit_memory mode (info : duo facts) op s (mem : cell_memory) :=
  change_one s
    (match mode with
     | TrackUpdates => edited_cells (stored_count (pick info s)) op (pick mem s)
     | ForgetWrites => []
     end) mem.

Definition hook_memory mode (info : duo facts) f s (mem : cell_memory) :=
  change_one s
    (match f with
     | ClearList => []
     | AppendSelf | TryAppendSelf =>
         match mode with
         | TrackUpdates => append_mark (stored_count (pick info s)) (pick mem s) (receiver_offset s)
         | ForgetWrites => []
         end
     | _ => pick mem s
     end) mem.
