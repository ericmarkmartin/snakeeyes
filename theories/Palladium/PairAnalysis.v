From Stdlib Require Import Bool ZArith Lia.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.Palladium Require Import Language Scope Named Lowering Sequences Analysis Infer
  Identity FrameAnalysis ListEdits CellAliases ListTransfer TransferCells.

Record pair_profile := PairProfile {
  families : duo array_kind;
  shared_class : bool
}.

(* Changing an object payload leaves the other object's count alone.
   An installation affects the class. Arbitrary reconfiguration can
   replace the entire slot table even across distinct classes. *)
Definition other_facts mode f (shared : bool) info :=
  Facts (stored_count info)
    (match f with
     | Reconfigure => None
     | Install _ => if shared then slot_after mode f (known_slot info) else known_slot info
     | _ => known_slot info
     end).

Definition pair_effect mode (profile : pair_profile) f s info :=
  focused s (update_facts mode f (pick info s))
    (other_facts mode f (shared_class profile) (pick info (other s))).

Definition receiver_at (hs : list hint) i :=
  match hs !! i with Some h => known_receiver h | None => None end.

Definition after_test s same h hs :=
  let refined := refine_all s same (origin h) hs in
  if same then refined else fresh_hint refined :: refined.

Definition join_paths (normal failure : bool) (yes no : option report) :=
  match normal, failure with
  | true, true =>
      match yes, no with
      | Some a, Some b => Some (join_report a b)
      | _, _ => None
      end
  | true, false => yes
  | false, true => no
  | false, false => None
  end.

Definition join_test s h :=
  join_paths (reachable_test s true h) (reachable_test s false h).

Definition independent_hook f :=
  match f with Keep | InspectRecord | MayFail | AbortCall => true | _ => false end.

Definition hook_paths f := join_paths (negb (always_aborts f)) (may_raise f).

Definition after_paths f yes late early :=
  hook_paths f (join_paths true true yes late) early.
Definition after_report f (next : option report) :=
  if always_aborts f then Some only_error else add_error true <$> next.

Inductive access := InBounds | OutOfRange | MayFailRead.

Definition classify_read info n :=
  if Z.ltb n 0 then OutOfRange else
  match stored_count info with
  | Some count => if Nat.ltb (Z.to_nat n) count then InBounds else OutOfRange
  | None => MayFailRead
  end.

Definition read_report info n (next : option report) :=
  match classify_read info n with
  | InBounds => next
  | OutOfRange => Some only_error
  | MayFailRead => add_error true <$> next
  end.

Definition edit_access (op : list_edit side) info :=
  match op with ReplaceFrom n _ => classify_read info n | _ => InBounds end.

Definition edit_paths op info :=
  match edit_access op info with
  | InBounds => join_paths true false
  | OutOfRange => join_paths false true
  | MayFailRead => join_paths true true
  end.

Definition edit_effect mode (op : list_edit side) s info :=
  change_one s (Facts
    (match mode with
     | TrackUpdates => edited_length op <$> stored_count (pick info s)
     | ForgetWrites => None
     end)
    (known_slot (pick info s))) info.

Definition edit_report (op : list_edit side) info (next : option report) :=
  match op with
  | ReplaceFrom n _ => read_report info n next
  | _ => next
  end.

(* Keep each prospective method's effects together until the
   continuation has been checked. The reader can update both
   receivers' facts and the sparse memory of retained aliases. *)
Definition pair_reader := list hint -> nat -> duo facts -> cell_memory ->
  (duo facts -> cell_memory -> report -> option report) -> option report.

Section Analyze.
  Variable mode : precision.
  Variable limit : Z.
  Variable profile : pair_profile.

  Definition read_length hs i info :=
    match receiver_at hs i with
    | Some s => measure limit (pick info s)
    | None => Report (Some (Interval 0 limit)) true
    end.

  Definition ordinary_reader : pair_reader :=
    λ hs i info mem visit, visit info mem (read_length hs i info).

  (* The Boolean stack marks locals whose identity is the reserved
     exception. A catch pushes a true mark. A copy preserves it. *)
  Fixpoint scan_reader (reader : pair_reader) info (mem : cell_memory) (hs : list hint) (errs : list bool)
      (ranges : list interval) (body : code paired_call) : option report :=
    match body with
    | Copy i next =>
        match hs !! i with
        | Some h => scan_reader reader info mem (h::hs) (default false (errs !! i)::errs) ranges next
        | None => None
        end
    | Call (ApplyHook f) i next =>
        if always_aborts f then Some only_error
        else if passive f then scan_reader reader info mem hs errs ranges next
        else match receiver_at hs i with
             | Some s => if allowed (pick (families profile) s) f
                 then add_error (may_raise f) <$>
                   scan_reader reader (pair_effect mode profile f s info)
                     (hook_memory mode info f s mem) hs errs ranges next
                 else None
             | None => None
             end
    | Call (EditList op) i next =>
        match receiver_at hs i with
        | Some s => match pick (families profile) s with
                    | ListPayload => edit_report op (pick info s)
                        (scan_reader reader (edit_effect mode op s info)
                          (edit_memory mode info op s mem) hs errs ranges next)
                    | TuplePayload => None
                    end
        | None => None
        end
    | Call (MayRaiseAfter f) i next =>
        if independent_hook f then after_report f (scan_reader reader info mem hs errs ranges next)
        else match receiver_at hs i with
             | Some s => if allowed (pick (families profile) s) f
                 then after_report f (scan_reader reader (pair_effect mode profile f s info)
                   (hook_memory mode info f s mem) hs errs ranges next)
                 else None
             | None => None
             end
    | Call (TransferList op) i next | TryCall (TransferList op) i next _ =>
        match receiver_at hs i with
        | Some s => match pick (families profile) s with
                    | ListPayload => scan_reader reader (transfer_effect op mode s info)
                        (transfer_memory op mode s info mem) hs errs ranges next
                    | TuplePayload => None
                    end
        | None => None
        end
    | BindItem i n next =>
        match receiver_at hs i with
        | Some s => read_report (pick info s) n
            (scan_reader reader info (save_read mem s n hs)
              (reload (pick mem s) n hs::hs) (false::errs) ranges next)
        | None => None
        end
    | TryCall (RequireIdentity s) i yes no =>
        match hs !! i with
        | Some h => join_test s h
            (scan_reader reader info mem (after_test s true h hs) errs ranges yes)
            (scan_reader reader info mem (after_test s false h hs) (true::errs) ranges no)
        | None => None
        end
    | TryCall (ApplyHook f) i yes no =>
        let caught := scan_reader reader info mem (fresh_hint hs::hs) (true::errs) ranges no in
        if independent_hook f then hook_paths f (scan_reader reader info mem hs errs ranges yes) caught
        else match receiver_at hs i with
             | Some s => if allowed (pick (families profile) s) f
                 then hook_paths f (scan_reader reader (pair_effect mode profile f s info)
                   (hook_memory mode info f s mem) hs errs ranges yes) caught
                 else None
             | None => None
             end
    | TryCall (EditList op) i yes no =>
        match receiver_at hs i with
        | Some s => match pick (families profile) s with
                    | ListPayload => edit_paths op (pick info s)
                        (scan_reader reader (edit_effect mode op s info) (edit_memory mode info op s mem)
                          hs errs ranges yes)
                        (scan_reader reader info mem (fresh_hint hs::hs) (true::errs) ranges no)
                    | TuplePayload => None
                    end
        | None => None
        end
    | TryCall (MayRaiseAfter f) i yes no =>
        let early := scan_reader reader info mem (fresh_hint hs::hs) (true::errs) ranges no in
        if independent_hook f then after_paths f (scan_reader reader info mem hs errs ranges yes) early early
        else match receiver_at hs i with
             | Some s => if allowed (pick (families profile) s) f
                 then let updated := pair_effect mode profile f s info in
                      let changed := hook_memory mode info f s mem in
                      after_paths f (scan_reader reader updated changed hs errs ranges yes)
                        (scan_reader reader updated changed (fresh_hint hs::hs) (true::errs) ranges no) early
                 else None
             | None => None
             end
    | RaiseLocal i => if default false (errs !! i) then Some only_error else None
    | ReturnLength i => reader hs i info mem (λ _ _ measured, Some measured)
    | ReturnConstant z => Some (single_value z)
    | BindLength i next =>
        reader hs i info mem (λ changed saved measured,
          continue_read measured (λ r, scan_reader reader changed saved hs errs (r::ranges) next))
    | IfZero i yes no =>
        match ranges !! i with
        | Some r => choose r (scan_reader reader info mem hs errs ranges yes)
              (scan_reader reader info mem hs errs ranges no)
        | None => None
        end
    | ReturnScalar i => succeeds <$> ranges !! i
    | _ => None
    end.

  Definition analyze_reader reader info body :=
    if check_scope 2 0 body then
      scan_reader reader info empty_memory initial_hints [false;false] [] body
    else None.

  Definition named_reader {Name} `{EqDecision Name} reader (a b : Name) info body :=
    match lower [a;b] [] body with
    | Some c => analyze_reader reader info c
    | None => None
    end.

  Definition scan_marked := scan_reader ordinary_reader.

  Definition scan_pair info mem (hs : list hint) :=
    scan_marked info mem hs (replicate (length hs) false).

  Definition infer_pair info := scan_pair info empty_memory.

  Definition analyze_pair info body :=
    if check_scope 2 0 body then infer_pair info initial_hints [] body else None.

  Definition analyze_named_pair {Name} `{EqDecision Name} (a b : Name) info body :=
    match lower [a;b] [] body with
    | Some c => analyze_pair info c
    | None => None
    end.

  Definition check_pair {Name} `{EqDecision Name} (a b : Name) info body value :=
    match analyze_named_pair a b info body with
    | Some r => proves_value r value
    | None => false
    end.
End Analyze.
