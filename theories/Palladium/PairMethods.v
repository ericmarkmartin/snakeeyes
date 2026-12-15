From Stdlib Require Import ZArith.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.Palladium Require Import Language Sequences Analysis Infer Named MethodInfer
  DynamicMethods Identity CellAliases PairAnalysis.

(* Use the very same method bodies as the one-receiver checker.
   Their callbacks run against the richer two-receiver runtime. *)
Definition lift_methods (implementations : length_slot -> option (hook * Z)) k :=
  match implementations k with
  | Some (f,z) => Some (ApplyHook f,z)
  | None => None
  end.

Definition with_slot info k := Facts (stored_count info) (Some k).

(* A successful class lookup refines every receiver of that class.
   No payload fact or object identity changes during selection. *)
Definition refine_slots profile s k (info : duo facts) :=
  focused s (with_slot (pick info s) k)
    (if shared_class profile then with_slot (pick info (other s)) k
     else pick info (other s)).

Section Analysis.
  Variable mode : precision.
  Variable limit : Z.
  Variable profile : pair_profile.
  Variable implementations : length_slot -> option (hook * Z).

  Definition paired_measurement s k info mem
      (visit : duo facts -> cell_memory -> report -> option report) :=
    match implementations k with
    | Some (f,z) =>
        if allowed (pick (families profile) s) f then
          visit (pair_effect mode profile f s info) (hook_memory mode info f s mem)
            (method_report limit f z)
        else None
    | None => visit info mem (measure limit (pick info s))
    end.

  (* If a table might contain a mutating method, an unclassified
     local must pass a receiver identity check before dispatch. *)
  Definition paired_dispatch keys : pair_reader :=
    λ hs i info mem visit,
      match receiver_at hs i with
      | None => None
      | Some s =>
          match known_slot (pick info s) with
          | Some k => paired_measurement s k info mem visit
          | None =>
              dispatch_options keys
                (λ k, paired_measurement s k (refine_slots profile s k info) mem visit)
                (visit info mem (measure limit (pick info s)))
          end
      end.

End Analysis.

Definition table_reader mode limit profile (table : method_table) :=
  match table with
  | [] => ordinary_reader limit
  | _ => paired_dispatch mode limit profile (table_lookup table) table.*1
  end.

Definition inspect_pair_table {Name} `{EqDecision Name} mode limit profile table :=
  named_reader (Name := Name) mode profile
    (table_reader mode limit profile table).
