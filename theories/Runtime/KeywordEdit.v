From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseKeywords
  ArgumentSlots KeywordCode KeywordFlow KeywordRun.

(* Five string-subclass comparisons and one non-string key which hashes
   and compares equal to the string "y". The tuple contains [first].
   Only the comparison for the indicated key invokes the callback. *)
Inductive scenario := Grow | Remove | Throw | Duplicate | Extra | Alias.
Definition first := 1%nat.
Definition early := 2%nat.
Definition late := 3%nat.
Definition lookup_error := 4%nat.
Definition type_error := 5%nat.
Definition kw_x : text := [120%Z].
Definition kw_y : text := [121%Z].
Definition kw_z : text := [122%Z].
Definition labels mode := match mode with Alias => [kw_x;kw_y] | _ => sparse_names end.
Definition shape mode := match mode with Alias => Pattern 2 0 0 | _ => Pattern 1 2 0 end.

Inductive event :=
| Store (x : nat)
| Drop (x : nat)
| Compare (key : text)
| Retire
| ReportError (why : diagnostic).

Record scene := Scene {
  behavior : scenario;
  compared : bool;
  history : list event
}.

Definition initial mode := Scene mode false [].
Definition note event w := Scene (behavior w) (compared w) (event :: history w).
Definition gone mode (changed : bool) :=
  match mode with Remove | Throw => changed | _ => false end.
Definition inserted mode (changed : bool) :=
  match mode with Duplicate | Extra => changed | _ => false end.
Definition has_last mode (changed : bool) :=
  match mode with Grow => changed | Alias => false | _ => true end.

(* Rows are indexed by lookup spellings. The last case represents a
   non-string key by its equal spelling, not by a Unicode-key claim. *)
Definition rows mode changed : list (text * nat) :=
  (if gone mode changed then [] else [(kw_y,early)]) ++
  (if has_last mode changed then [(kw_z,late)] else []) ++
  (if inserted mode changed then [(kw_x,first)] else []).
Definition count mode := length (rows mode false).
Definition task mode := compile (shape mode) (labels mode) [first] (count mode).
Definition trigger mode := match mode with Grow | Alias => kw_y | _ => kw_z end.

Definition after_compare key w :=
  let mode := behavior w in
  let now := Scene mode true (Compare key :: history w) in
  if gone mode true && negb (compared w) then note Retire now else now.

Definition find_key key w :=
  option_map snd (List.find (λ entry, bool_decide (entry.1 = key))
    (rows (behavior w) (compared w))).

Definition compare_key key w :=
  if bool_decide (key = trigger (behavior w)) then
    let next := after_compare key w in
    match behavior w with
    | Throw => (Raised lookup_error,next)
    | Duplicate => (Returned None,next)
    | _ => (Returned (find_key key next),next)
    end
  else (Returned (find_key key w),w).

Definition model : machine scene nat nat :=
  Machine compare_key (λ x, note (Store x)) (λ x, note (Drop x))
    (λ why w, (type_error,note (ReportError why) w)).

Definition prefix_events := [Drop first; Store first].
Definition early_events := Drop early :: Store early :: prefix_events.
Definition later_events := Compare kw_z :: early_events.
Definition finished mode :=
  Scene mode true
    (match mode with
     | Grow | Alias => Drop early :: Store early :: Compare kw_y :: prefix_events
     | Remove => Drop late :: Store late :: Retire :: later_events
     | Throw => Retire :: later_events
     | Duplicate => ReportError (Problem DuplicateArgument) :: Drop first :: later_events
     | Extra => Drop late :: Store late :: later_events
     end).

Definition response mode : report nat nat :=
  match mode with
  | Grow | Alias => accepted [first;early]
  | Remove | Extra => accepted [first;early;late]
  | Throw => Report [Some first;Some early] (Raised lookup_error)
  | Duplicate => Report [Some first;Some early;None] (Raised type_error)
  end.

Theorem computed mode :
  let result := execute model (task mode) (initial mode) in
  erase result.1 = response mode /\ result.2 = finished mode.
Proof. by destruct mode; split. Qed.

Theorem outcome mode out after :
  run (as_operations model) (task mode) (initial mode) out after ->
  erase out = response mode /\ after = finished mode.
Proof. rewrite run_iff. intros [-> ->]. apply computed. Qed.

Lemma input_space mode : space (task mode) <= length (labels mode).
Proof. apply enough. Qed.

Lemma inputs mode : admissible (λ x, x = first) (task mode).
Proof. apply compile_inputs. by repeat constructor. Qed.

Lemma published_early mode out after :
  run (as_operations model) (task mode) (initial mode) out after ->
  exists w, writes out !! 1 = Some (Some (w,early)) /\ gone (behavior w) (compared w) = false.
Proof.
  rewrite run_iff. intros [-> _]. destruct mode; eexists; split; reflexivity.
Qed.

Lemma missed_new_keyword :
  find_key kw_z (finished Grow) = Some late /\ writes (response Grow) !! 2 = None.
Proof. done. Qed.

Lemma duplicate_skipped :
  find_key kw_x (finished Extra) = Some first /\ status (response Extra) = Returned tt.
Proof. done. Qed.

Lemma patch_erased {W O E V : Type} (encode : O -> V) old (r : record W O E) :
  patch (λ saved, encode saved.2) old (writes r) = patch encode old (writes (erase r)).
Proof.
  rewrite /erase /=. revert old. induction (writes r) as [|[entry|] rest IH];
    intros [|v vs]; simpl; try done; by rewrite IH.
Qed.

Lemma valid_x : parameter_name kw_x.
Proof. rewrite /parameter_name /kw_x /valid_text /codepoint !Forall_singleton. repeat split; try done; lia. Qed.
Lemma valid_y : parameter_name kw_y.
Proof. rewrite /parameter_name /kw_y /valid_text /codepoint !Forall_singleton. repeat split; try done; lia. Qed.
Lemma valid_z : parameter_name kw_z.
Proof. rewrite /parameter_name /kw_z /valid_text /codepoint !Forall_singleton. repeat split; try done; lia. Qed.

Lemma valid_pair : signature (Pattern 2 0 0) [kw_x;kw_y].
Proof.
  split; first done. exists 0,[kw_x;kw_y]. split; first done. split; first lia. split.
  - repeat constructor; rewrite ?elem_of_cons ?elem_of_nil; unfold kw_x,kw_y; naive_solver.
  - rewrite Forall_cons Forall_singleton. auto using valid_x,valid_y.
Qed.

Lemma valid_triple : signature (Pattern 1 2 0) [kw_x;kw_y;kw_z].
Proof.
  split; first done. exists 0,[kw_x;kw_y;kw_z]. split; first done. split; first lia. split.
  - repeat constructor; rewrite ?elem_of_cons ?elem_of_nil; unfold kw_x,kw_y,kw_z; naive_solver.
  - rewrite !Forall_cons Forall_nil. auto using valid_x,valid_y,valid_z.
Qed.

Lemma valid_labels mode : signature (shape mode) (labels mode).
Proof. destruct mode; first [apply valid_triple|apply valid_pair]. Qed.
