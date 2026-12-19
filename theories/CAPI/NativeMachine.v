From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Result Effects Interop CallStack Participants.

(* A sequential native participant. Only external imports, absent from
   the Caesium function table, may cross this boundary. A suspended
   call retains the *whole* evaluation context, including any C frames.
   The heap lives in the shared world, never in a saved snapshot. *)
Definition context := list lang_ectx.
Definition plug : context -> runtime_expr -> runtime_expr :=
  @ectxi_language.fill c_ectxi_lang.
Definition invoke_c (a : addr) (vs : list val) :=
  to_rtexpr (Call (Val (fn_loc a)) (Val <$> vs)).
Definition c_step (e : runtime_expr) (σ : state) (next : runtime_expr) (τ : state) :=
  language.prim_step (l:=c_lang) e σ [] next τ [].

Lemma under_context K e σ next τ :
  runtime_step e σ [] next τ [] ->
  c_step (plug K e) σ (plug K next) τ.
Proof. intros H. exact (@Ectx_step c_ectx_lang _ _ _ _ _ _ K e next eq_refl eq_refl H). Qed.

Record pointers (Id : Type) := Pointers {
  address_of : Id -> loc;
  different_objects : Inj (=) (=) address_of;
  object_non_null : ∀ x, address_of x ≠ NULL_loc
}.
Arguments Pointers {Id} _ _ _.
Arguments address_of {Id} _.
Arguments different_objects {Id} _.
Arguments object_non_null {Id} _.

Definition object_value {Id} (ptr : pointers Id) (x : Id) : val :=
  val_of_loc (address_of ptr x).

Definition exit_value {Id} (ptr : pointers Id) (out : api_result Id Id) : val :=
  match out with
  | Returned x => object_value ptr x
  | Raised _ => val_of_loc NULL_loc
  end.

Lemma exit_value_inj {Id} (ptr : pointers Id) (r s : api_result Id Id) :
  pending r = pending s -> exit_value ptr r = exit_value ptr s -> r = s.
Proof.
  destruct r, s; simpl; intros H Hv; try discriminate; last by simplify_eq.
  apply (inj val_of_loc) in Hv. by apply (different_objects ptr) in Hv; subst.
Qed.

(* Imports may either finish in one step, or call an object and
   receive its C-encoded result and pending exception on resumption.
   The import relation specifies its own allowed arities and effects. *)
Inductive service (Id : Type) :=
| Immediate (v : val) (err : option Id)
| Invoke (f : Id) (xs : list Id).
Arguments Immediate {Id} _ _.
Arguments Invoke {Id} _ _.

Inductive task (Id : Type) :=
| Running (e : runtime_expr)
| Missing (f : Id) (xs : list Id)
| Completing (e : runtime_expr) (r : api_result Id Id).
Arguments Running {Id} _.
Arguments Missing {Id} _ _.
Arguments Completing {Id} _ _.

(* A runtime may have closed C work to do before returning its answer.
   The optional expression runs in the caller's heap. Its C return
   value is ignored. The answer becomes visible only on completion. *)
Definition resolution (W Id : Type) :=
  (Id -> list Id -> W -> api_result Id Id * option runtime_expr -> W -> Prop)%type.

Definition immediate_only {W Id} (action : positional W Id Id) : resolution W Id :=
  λ f xs s plan u, match plan.2 with
  | None => action f xs s plan.1 u
  | Some _ => False
  end.

Section Participant.
  Context {W Id Native : Type}.
  Variable ptr : pointers Id.
  Variable launch_c : Native -> Id -> list Id -> option runtime_expr.
  Variable imports : addr -> list val -> W -> option Id -> service Id -> W -> Prop.
  (* A missing call is handled by the runtime. The binding may
     synchronize its private exception slot with the logical exit. *)
  Variable fallback : resolution (W * state) Id.

  Definition begin_c (key : option Native) f xs : task Id :=
    match key ≫= (λ label, launch_c label f xs) with
    | Some e => Running e
    | None => Missing f xs
    end.

  Definition resume_c (K : context) (out : api_result Id Id) : task Id :=
    Running (plug K (of_val (exit_value ptr out))).

  Inductive move_c : task Id -> (W * state) * option Id ->
      command Id Id (task Id) context -> W * state -> Prop :=
  | Instruction e σ next τ w err :
      c_step e σ next τ ->
      move_c (Running e) ((w,σ),err) (Continue (Running next) err) (w,τ)
  | Imported K a vs σ w err v err' after :
      σ.(st_fntbl) !! a = None ->
      imports a vs w err (Immediate v err') after ->
      move_c (Running (plug K (invoke_c a vs))) ((w,σ),err)
        (Continue (Running (plug K (of_val v))) err') (after,σ)
  | Reenter K a vs σ w err f xs after :
      σ.(st_fntbl) !! a = None ->
      imports a vs w err (Invoke f xs) after ->
      move_c (Running (plug K (invoke_c a vs))) ((w,σ),err)
        (Request f xs K) (after,σ)
  | Exit σ w out :
      move_c (Running (of_val (exit_value ptr out))) ((w,σ),pending out)
        (Respond out) (w,σ)
  | Unavailable σ w f xs out after :
      fallback f xs (w,σ) (out,None) after ->
      move_c (Missing f xs) ((w,σ),None) (Respond out) after
  | StartCompletion σ w f xs out e after :
      fallback f xs (w,σ) (out,Some e) after ->
      move_c (Missing f xs) ((w,σ),None) (Continue (Completing e out) None) after
  | CompletionStep e σ next τ w out :
      c_step e σ next τ ->
      move_c (Completing e out) ((w,σ),None) (Continue (Completing next out) None) (w,τ)
  | CompletionDone v σ w out :
      move_c (Completing (of_val v) out) ((w,σ),None) (Respond out) (w,σ).

  Definition native_with_resolver := Participant begin_c move_c resume_c.
End Participant.

Definition native_with_fallback {W Id Native} (ptr : pointers Id)
    (launch : Native -> Id -> list Id -> option runtime_expr) imports
    (fallback : positional (W * state) Id Id) :=
  native_with_resolver ptr launch imports (immediate_only fallback).

(* Keep the original binding for clients whose runtime effects are
   entirely described by W. A successful or failed fallback leaves
   every physical byte and function-table entry unchanged. *)
Definition keep_state {W Id} (fallback : positional W Id Id) : positional (W * state) Id Id :=
  λ f xs w r u, fallback f xs w.1 r u.1 ∧ u.2 = w.2.

Definition keep_c {W Id} (fallback : positional W Id Id) :=
  immediate_only (keep_state fallback).

Definition caesium_participant {W Id Native} (ptr : pointers Id)
    (launch : Native -> Id -> list Id -> option runtime_expr) imports
    (fallback : positional W Id Id) :=
  native_with_resolver ptr launch imports (keep_c fallback).
