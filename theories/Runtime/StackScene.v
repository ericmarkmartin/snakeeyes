From Stdlib Require Import ssreflect ZArith.
From stdpp Require Import gmap gmultiset list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Attributes GraphEdit Methods
  Calls MethodLookup VectorArguments VectorCall VectorCases StackCall.

(* The selected receiver, class and method use the same identities as
   VectorCases. The old descriptor stays allocated so it can be owned
   by a suspended caller. Three reserved identities represent errors. *)
Definition lookup_error := 10.
Definition memory_error := 12.
Definition call_error := 2.
Inductive attempt := Normal | LookupFault | NoSpace | BodyFault | SixFault.
Inductive event :=
| ReplaceMethod
| Reserve (n : nat)
| Enter (f : nat) (xs : list nat)
| Free (n : nat) (err : option nat)
| DropTarget (t : method_target nat) (err : option nat).
Record scene := Scene {
  installed : bool;
  mode : attempt;
  areas : gmultiset nat;
  events : list event
}.
Definition start m := Scene false m ∅ [].
Definition log w e := Scene (installed w) (mode w) (areas w) (events w ++ [e]).
Definition rebind w := Scene true (mode w) (areas w) (events w ++ [ReplaceMethod]).
Definition replacement := <[3 := Some (put_attribute vm_getter run_name 4)]> (vm_graph false).
Definition pool w := if installed w then replacement else vm_graph false.

Definition obtain n w : api_result unit nat * scene :=
  match mode w with
  | NoSpace => (Raised memory_error, log w (Reserve n))
  | _ => (Returned tt, Scene (installed w) (mode w) (areas w ⊎ {[+ n +]}) (events w ++ [Reserve n]))
  end.
Definition give_back n err w :=
  Scene (installed w) (mode w) (areas w ∖ {[+ n +]}) (events w ++ [Free n err]).
Definition returns_pair {A} (reply : scene -> api_result A nat * scene) : effect scene A nat :=
  λ w out next, out = (reply w).1 ∧ next = (reply w).2.
Definition memory : stack_memory scene nat :=
  Memory (λ n, returns_pair (obtain n))
    (λ n err w next, n ∈ areas w ∧ next = give_back n err w).

Definition get_answer w : api_result nat nat :=
  match mode w with LookupFault => Raised lookup_error | _ => Returned 4 end.
Definition selected x name := Nat.eqb x 6 && Nat.eqb name 9.
Definition resolve x name w : api_result (nat * bool) nat * scene :=
  if selected x name then
    if installed w then (Returned (4,true),w)
    else (match get_answer w with Returned f => Returned (f,false) | Raised e => Raised e end,
          rebind w)
  else (Raised lookup_error,w).

Definition answer f xs w :=
  if Nat.eqb f 4 then
    match mode w with
    | BodyFault => Raised call_error
    | SixFault => if Nat.eqb (length xs) 6 then Raised call_error else Returned (hd 4 xs)
    | _ => Returned (hd 4 xs)
    end
  else Raised call_error.
Definition call_reply f xs w := (answer f xs w, log w (Enter f xs)).

Definition attrs : attribute_model scene nat unit nat := {|
  graph := pool;
  ancestors := λ _ _, [];
  descriptor := λ _ d, if Nat.eqb d 5 then DescriptorSlots (Some tt) (Some tt)
                        else DescriptorSlots None None;
  plain_name := λ _ _ k, if Nat.eqb k 9 then Some run_name else None;
  invoke_get := λ _ d x w out next, d = 5 ∧ x = 6 ∧ out = get_answer w ∧ next = rebind w;
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Definition protocol : method_lookup scene nat nat := {|
  ordinary_access := λ _ x name, negb (selected x name);
  direct_descriptor := λ _ d, Nat.eqb d 4;
  attribute_access := λ _ _ w out next, out = Raised lookup_error ∧ next = w;
  opaque_method := λ _ _ _ _ _, False
|}.

Definition methods_here : method_model scene nat unit nat := {|
  method_attrs := attrs;
  direct_plan := λ _ _ _, None;
  call_function := λ f xs, returns_pair (call_reply f xs);
  drop_target := λ t err w next, next = log w (DropTarget t err)
|}.

Definition calls_here : call_model scene nat nat := {|
  tuple_args := λ _ x, x = 11;
  dict_args := λ _ _, False;
  dispatch := λ _ f, if Nat.eqb f 4 then VectorCall else NotCallable;
  invoke := λ _ _ _ _ _ _ _, False;
  actual_type := λ w x, match pool w !! x with Some (Some d) => class_id d | _ => 7 end;
  is_type := λ w, is_class (pool w);
  flags := λ _ _, 0%Z;
  subtype := λ _ x y, Nat.eqb x y;
  test_type := λ _ _ _ _ _ _, False;
  type_field_value := λ _ _ _ _ _, False;
  is_text := λ _ x, x = 9
|}.

Definition model : vector_model scene nat unit unit nat := {|
  calls := calls_here;
  methods := methods_here;
  name_key := λ _ _, None;
  lookup_method := get_method attrs protocol;
  keyword_call := λ _ _ _ _ _, False
|}.

Lemma exact_lookup x name w :
  effect_at (lookup_method model x name) w (resolve x name w).1 (resolve x name w).2.
Proof.
  intros out next. change (lookup_method model x name) with (get_method attrs protocol x name).
  rewrite /resolve. destruct (selected x name) eqn:Hsel.
  - unfold selected in Hsel. apply andb_true_iff in Hsel as [Hx Hname].
    apply Nat.eqb_eq in Hx. apply Nat.eqb_eq in Hname. subst x name.
    destruct w as [installed m rs log]. destruct installed.
    + exact (projected_method attrs protocol 6 9 (Scene true m rs log) 4 true (eq_refl _) out next).
    + rewrite (generic_method attrs protocol 6 9 (Scene false m rs log) _ _ (eq_refl _)) as_bound_exact.
      have Hgeneric : ∀ r, generic_get attrs 6 9 (Scene false m rs log) r next <->
          r = get_answer (Scene false m rs log) ∧ next = rebind (Scene false m rs log).
      { intros r. change (5 = 5 ∧ 6 = 6 ∧ r = get_answer (Scene false m rs log) ∧
          next = rebind (Scene false m rs log) <->
          r = get_answer (Scene false m rs log) ∧ next = rebind (Scene false m rs log)). tauto. }
      destruct out as [[f b]|e]; rewrite Hgeneric /get_answer; destruct m; simpl;
        split; intros H; repeat match type of H with _ ∧ _ => destruct H as [? H] end;
        simplify_eq; done.
  - have Hordinary : ordinary_access protocol w x name = true.
    { change (negb (selected x name) = true). by rewrite Hsel. }
    rewrite (ordinary_method attrs protocol x name w _ _ Hordinary) as_bound_exact.
    by destruct out as [[f b]|e]; simpl; naive_solver.
Qed.

Lemma exact_direct f xs w :
  effect_at (direct model f (VectorArgs xs [])) w (answer f xs w) (log w (Enter f xs)).
Proof.
  intros out next. split; first by intros [H _].
  intros [-> ->]. split; first done.
  change (match answer f xs w with Returned _ => (if Nat.eqb f 4 then VectorCall else NotCallable)
    ≠ NotCallable | Raised _ => True end).
  rewrite /answer. destruct (Nat.eqb f 4); last done.
  by destruct (mode w); try destruct (Nat.eqb (length xs) 6).
Qed.

Lemma name_live w : live (pool w) 9.
Proof. exists (vm_obj 7). by unfold pool; destruct (installed w). Qed.
Lemma self_live w : live (pool w) 6.
Proof. exists (vm_obj 3). by unfold pool; destruct (installed w). Qed.
Lemma target_live w : live (pool w) 4.
Proof. exists (vm_obj 7). by unfold pool; destruct (installed w). Qed.
Lemma missing_live w : live (pool w) lookup_error.
Proof. exists (vm_obj 7). by unfold pool; destruct (installed w). Qed.
Lemma exhausted_live w : live (pool w) memory_error.
Proof. exists (vm_obj 7). by unfold pool; destruct (installed w). Qed.
Lemma body_error_live w : live (pool w) call_error.
Proof. exists (vm_obj 0). by unfold pool; destruct (installed w). Qed.

Lemma rebind_edit w : graph_edit (pool w) (pool (rebind w)).
Proof.
  destruct w as [[] m rs log]; first apply SameGraph.
  apply (PutField _ 3 vm_getter run_name 4); [done|apply target_live].
Qed.

Lemma lookup_edit x n w :
  let r := resolve x n w in
  graph_edit (pool w) (pool r.2) ∧ areas r.2 = areas w ∧
  match r.1 with Returned p => live (pool r.2) p.1 | Raised e => live (pool r.2) e end.
Proof.
  rewrite /resolve. destruct (selected x n); last by split; [apply SameGraph|split; [done|apply missing_live]].
  destruct (installed w); first by split; [apply SameGraph|split; [done|apply target_live]].
  split; first apply rebind_edit. split; first done.
  rewrite /get_answer. destruct (mode w);
    first [exact (target_live (rebind w)) | exact (missing_live (rebind w))].
Qed.

Lemma answer_live f xs w :
  Forall (live (pool w)) xs ->
  match answer f xs w with Returned x | Raised x => live (pool w) x end.
Proof.
  intros Hxs. have Hhead : live (pool w) (hd 4 xs).
  { destruct xs; first apply target_live. by apply Forall_cons in Hxs as [Hx _]. }
  rewrite /answer. destruct (Nat.eqb f 4); last apply body_error_live.
  destruct (mode w); try done; try destruct (Nat.eqb (length xs) 6); try done; apply body_error_live.
Qed.
