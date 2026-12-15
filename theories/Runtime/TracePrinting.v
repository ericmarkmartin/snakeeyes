From Stdlib Require Import List Bool ZArith Lia.
From SnakeEyes.Runtime Require Import Result Effects Text FileObjects ExceptionFields Traceback.
Import ListNotations.
Local Open Scope Z_scope.

(* Filename and function name are object identities. The line is
   resolved from tb_lineno or the traceback's saved instruction offset,
   not the frame's current execution line. *)
Record site (O : Type) := Site {
  filename : O;
  function_name : O;
  line_number : Z
}.
Arguments Site {O} _ _ _.
Arguments filename {O} _.
Arguments function_name {O} _.
Arguments line_number {O} _.

Inductive output (O : Type) :=
  | FrameLine (at_site : site O)
  | Repeated (additional : nat).
Arguments FrameLine {O} _.
Arguments Repeated {O} _.

Definition header : text := [84;114;97;99;101;98;97;99;107;32;40;109;111;115;116;32;114;101;99;101;110;116;32;99;97;108;108;32;108;97;115;116;41;58;10].

(* An absent or non-integer tracebacklimit uses 1000. A positive
   integer too large for the binding's long is saturated. *)
Definition limit maximum configured :=
  match configured with
  | None => 1000
  | Some n => Z.min maximum n
  end.

Definition trim {O} (depth : Z) (nodes : list O) :=
  skipn (length nodes - Z.to_nat depth) nodes.

Lemma trim_length {O} depth (nodes : list O) :
  length (trim depth nodes) = Nat.min (length nodes) (Z.to_nat depth).
Proof. unfold trim. rewrite length_skipn. lia. Qed.

Record print_model (W O E : Type) := {
  traces : trace_model W O E;
  files : file_model W O E;
  same : forall x y : O, {x = y} + {x <> y};
  (* A callback may edit tb_next. Nodes in active use must stay live. *)
  retained : W -> O -> O -> Prop;
  get_limit : effect W (option Z) E;
  position : W -> O -> site O;
  format : output O -> effect W O E;
  display_source : O -> site O -> effect W unit E;
  keyboard_interrupt : W -> E -> bool;
  clear : E -> W -> W -> Prop;
  poll : effect W unit E
}.
Arguments traces {W O E} _.
Arguments files {W O E} _.
Arguments same {W O E} _.
Arguments retained {W O E} _.
Arguments get_limit {W O E} _.
Arguments position {W O E} _.
Arguments format {W O E} _.
Arguments display_source {W O E} _.
Arguments keyboard_interrupt {W O E} _.
Arguments clear {W O E} _.
Arguments poll {W O E} _.

Section Print.
  Context {W O E : Type}.
  Variable model : print_model W O E.
  Let tm := traces model.
  Let fm := files model.
  Local Notation status := (api_result unit E).

  Definition printable w root file :=
    match root with
    | None => True
    | Some tb => is_trace (fields tm) w tb /\ retained model w tb file
    end.

  Definition repeats (previous : option (site O)) current :=
    match previous with
    | None => false
    | Some prev =>
        if same model (filename prev) (filename current) then
          if same model (function_name prev) (function_name current) then
            negb (line_number prev =? -1) && (line_number prev =? line_number current)
          else false
        else false
    end.

  Definition run_length previous count current :=
    if repeats previous current then S count else 1%nat.

  Definition emit file event :=
    chain (format model event)
      (fun line => cleanup (FileObjects.release fm) line
        (write_object fm (Some line) (Some file) 1)).

  Definition flush file count :=
    if (3 <? count)%nat then emit file (Repeated (count - 3)) else succeed tt.

  (* Ordinary source-display failures are nonfatal. An interrupt, an
     error writing the frame header or a failed signal check propagates. *)
  Definition source file current : effect W unit E :=
    fun w out after =>
      exists displayed mid, display_source model file current w displayed mid /\
        match displayed with
        | Returned _ => out = Returned tt /\ after = mid
        | Raised e =>
            if keyboard_interrupt model mid e then out = Raised e /\ after = mid
            else out = Returned tt /\ clear model e mid after
        end.

  Definition show_frame file current :=
    chain (emit file (FrameLine current)) (fun _ =>
      chain (source file current) (fun _ => poll model)).

  Definition item file previous count current :=
    chain (if repeats previous current then succeed tt else flush file count)
      (fun _ => if (run_length previous count current <=? 3)%nat
                then show_frame file current else succeed tt).

  Lemma suppressed file previous count current w out after :
    repeats previous current = true -> (3 <= count)%nat ->
    item file previous count current w out after -> out = Returned tt /\ after = w.
  Proof.
    intros Hsame Hcount. unfold item, run_length. rewrite Hsame.
    rewrite (proj2 (Nat.leb_gt (S count) 3)) by lia.
    intros [[[]|e] [mid [[H ->] Hnext]]]; [exact Hnext|discriminate].
  Qed.

  Lemma repeated_frame s :
    line_number s <> -1 -> repeats (Some s) s = true.
  Proof.
    intros Hline. unfold repeats. destruct (same _ _ _); [|contradiction].
    destruct (same _ _ _); [|contradiction].
    apply Z.eqb_neq in Hline. now rewrite Hline, Z.eqb_refl.
  Qed.

  (* The header write precedes depth calculation. No output occurs
     during this first pass. A second pass reads each next pointer in
     the world left by the current frame's callbacks. *)
  Inductive path w : option O -> list O -> Prop :=
  | EndPath : path w None []
  | NextPath tb entry rest : node_at tm w tb = Some entry ->
      path w (next entry) rest -> path w (Some tb) (tb :: rest).

  Inductive walk file : option O -> option (site O) -> nat -> effect W unit E :=
  | Finish previous count w out after :
      flush file count w out after -> walk file None previous count w out after
  | Fail tb previous count w entry e after :
      node_at tm w tb = Some entry ->
      item file previous count (position model w tb) w (Raised e) after ->
      walk file (Some tb) previous count w (Raised e) after
  | Continue tb previous count w entry mid committed out after :
      node_at tm w tb = Some entry ->
      item file previous count (position model w tb) w (Returned tt) mid ->
      node_at tm mid tb = Some committed ->
      walk file (next committed) (Some (position model w tb))
        (run_length previous count (position model w tb)) mid out after ->
      walk file (Some tb) previous count w out after.

  Definition body tb file depth : effect W unit E :=
    fun w out after => exists nodes, path w (Some tb) nodes /\
      walk file (hd_error (trim depth nodes)) None 0%nat w out after.

  Variable maximum : Z.

  Definition with_limit tb file configured :=
    let depth := limit maximum configured in
    if depth <=? 0 then succeed tt
    else chain (write_text fm header (Some file) None) (fun _ => body tb file depth).

  Definition print_trace root file : effect W unit E :=
    match root with
    | None => succeed tt
    | Some tb => chain (get_limit model) (with_limit tb file)
    end.

  Lemma disabled tb file w out after n :
    n <= 0 ->
    (forall result mid, get_limit model w result mid ->
       result = Returned (Some n) /\ mid = w) ->
    print_trace (Some tb) file w out after -> out = Returned tt /\ after = w.
  Proof.
    intros Hn Hlimit [result [mid [Hget Hrest]]].
    destruct (Hlimit _ _ Hget) as [-> ->].
    unfold with_limit, limit in Hrest.
    rewrite (proj2 (Z.leb_le (Z.min maximum n) 0)) in Hrest by lia. exact Hrest.
  Qed.
End Print.
