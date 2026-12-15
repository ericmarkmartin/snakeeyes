From Stdlib Require Import String List ZArith Bool Lia.
From SnakeEyes.Runtime Require Import Result Effects OnError Text Codecs Lookup Names Metadata
  Modules ModuleDef ModuleFunctions ExtensionDef.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Definition abi_version := 3.
Definition api_version := 1013.
Definition compatible v := (v =? abi_version) || (v =? api_version).

Fixpoint c_prefix (s : text) :=
  match s with [] | 0 :: _ => [] | c :: rest => c :: c_prefix rest end.

(* A package context is consumed once, and only if it contains a dot
   followed by the exact name given to PyModule_Create2. *)
Fixpoint leaf (backwards : text) : option text :=
  match backwards with
  | [] => None
  | 46 :: _ => Some []
  | c :: rest => option_map (cons c) (leaf rest)
  end.

Definition resolve (name : text) (context : option text) :=
  match context with
  | None => None
  | Some full =>
      match leaf (rev full) with
      | None => None
      | Some suffix => if list_eq_dec Z.eq_dec (rev name) suffix then Some full else None
      end
  end.

Example qualified :
  resolve (ascii "test") (Some (ascii "a.b.test")) = Some (ascii "a.b.test").
Proof. reflexivity. Qed.
Example unqualified : resolve (ascii "test") (Some (ascii "test")) = None.
Proof. reflexivity. Qed.
Example different : resolve (ascii "a") (Some (ascii "a.b")) = None.
Proof. reflexivity. Qed.

Inductive problem :=
  | ImportUnavailable | LegacySlots | NegativeSize | InvalidTable (why : invalid_slot)
  | SilentCreate | UnreportedCreate | NonModuleState | NonModuleExec.

Record creation (W O D Fn E : Type) := {
  ext : extensions W O D Fn E;
  imports_ready : W -> bool;
  package_context : W -> option text;
  consume : text -> W -> W -> Prop;
  mismatch : text -> Z -> effect W unit E;
  main : W -> bool;
  own_gil : W -> bool;
  check_interpreter : text -> effect W unit E;
  (* A raw create callback can return NULL without setting an error,
     or a new reference and a pending error at the same time. *)
  invoke : Fn -> O -> D -> W -> option O -> option E -> W -> Prop;
  link : D -> O -> bool -> W -> W -> Prop;
  fail : problem -> text -> option E -> W -> E -> W -> Prop
}.
Arguments ext {W O D Fn E} _.
Arguments imports_ready {W O D Fn E} _.
Arguments package_context {W O D Fn E} _.
Arguments consume {W O D Fn E} _.
Arguments mismatch {W O D Fn E} _.
Arguments main {W O D Fn E} _.
Arguments own_gil {W O D Fn E} _.
Arguments check_interpreter {W O D Fn E} _.
Arguments invoke {W O D Fn E} _.
Arguments link {W O D Fn E} _.
Arguments fail {W O D Fn E} _.

Section Creation.
  Context {W O D Fn E : Type}.
  Variable m : creation W O D Fn E.
  Variable limit : Z.
  Let extm := ext m.
  Let mm := module_ops extm.
  Let desc := body extm.
  Let mo := method_ops extm.
  Let release := release_value mm.
  Local Notation status := (effect W unit E).

  Definition begin_init d : status :=
    fun w out after => out = Returned tt /\ initialize (numbers extm) limit d w after.

  Definition version_check nm v :=
    if compatible v then succeed tt else mismatch m nm v.

  Definition package nm : effect W text E :=
    fun w out after =>
      match resolve nm (package_context m w) with
      | None => succeed nm w out after
      | Some full => out = Returned full /\ consume m full w after /\ package_context m after = None
      end.

  Definition associate d x (reset : bool) : status :=
    fun w out after => out = Returned tt /\ link m d x reset w after /\
      exists old, modules mm w x = Some old /\
        modules mm after x = Some (ModuleData (namespace_dict old) (Some d)
          (if reset then None else state old)).

  Definition set_doc d x : status :=
    match doc (desc d) with None => succeed tt | Some raw => document mm x raw end.

  Definition legacy_fields d x : status :=
    let n := size (desc d) in
    chain (if 0 <? n then ensure_state extm x n else succeed tt) (fun _ =>
      chain (match methods (desc d) with None => succeed tt | Some ds => add_functions mo x ds end)
        (fun _ => chain (set_doc d x) (fun _ => associate d x false))).

  Definition single d v : effect W O E :=
    let nm := name (desc d) in
    fun w =>
      if imports_ready m w then
        chain (begin_init d) (fun _ =>
        chain (version_check nm v) (fun _ =>
          if present (slots (desc d)) then reject (fail m LegacySlots nm None)
          else chain (package nm) (fun resolved =>
            chain (new_module mm resolved) (fun x =>
              on_error release x (chain (legacy_fields d x) (fun _ => succeed x)))))) w
      else reject (fail m ImportUnavailable [] None) w.

  (* A successful single-phase creation installs the definition last.
     A failure before this point can still leave its index assigned. *)
  Lemma single_linked d v w x after :
    single d v w (Returned x) after ->
    present (slots (desc d)) = false /\
    exists ns st, modules mm after x = Some (ModuleData ns (Some d) st).
  Proof.
    unfold single. destruct (imports_ready m w); [|intros [e [H _]]; discriminate].
    rewrite !chain_returned. intros [_ [ready [_ H]]].
    apply chain_returned in H. destruct H as [_ [checked [_ H]]].
    destruct (present (slots (desc d))); [destruct H as [e [H _]]; discriminate|].
    split; [reflexivity|]. apply chain_returned in H. destruct H as [nm [ctx [_ H]]].
    apply chain_returned in H. destruct H as [obj [made [_ H]]].
    apply keep_success in H. apply chain_returned in H.
    destruct H as [[] [final [Hfields [Heq ->]]]]. injection Heq as ->.
    unfold legacy_fields in Hfields.
    do 3 (apply chain_returned in Hfields; destruct Hfields as [_ [? [_ Hfields]]]).
    destruct Hfields as [_ [_ [old [_ Hlink]]]]. eauto.
  Qed.

  Definition read_spec spec :=
    read_name (names mm) Attribute spec (ascii "name").

  Definition utf8 obj : effect W text E :=
    fun w out after => cache_utf8 mm obj w out after /\
      match out with
      | Raised _ => True
      | Returned raw => exists s, string_view (strings (codec_ops mm)) w obj s /\
          encode_relation (codec_ops mm) w UTF8 None obj s raw
      end.

  Definition checked_plan d nm : effect W (plan Fn) E :=
    if size (desc d) <? 0 then reject (fail m NegativeSize nm None) else
    match validate (desc d) with
    | Raised why => reject (fail m (InvalidTable why) nm None)
    | Returned plan => fun w =>
        if needs_check (main m w) (own_gil m w) plan
        then chain (check_interpreter m nm) (fun _ => succeed plan) w
        else succeed plan w
    end.

  Definition prepare d obj version :=
    chain (utf8 obj) (fun raw =>
      let nm := c_prefix raw in
      chain (version_check nm version) (fun _ =>
        chain (checked_plan d nm) (fun plan => succeed (nm,plan)))).

  Definition create d spec obj p w candidate err after :=
    match creator p with
    | Some fn => invoke m fn spec d w candidate err after
    | None => exists out, new_named mm obj w out after /\
        (candidate, err) = encode_result (@Some O) None out
    end.

  Definition accept d x nm (p : plan Fn) : status := fun w =>
    match modules mm w x with
    | Some _ => associate d x true w
    | None =>
        if requires_module (desc d) then reject (fail m NonModuleState nm None) w
        else if has_exec p then reject (fail m NonModuleExec nm None) w
        else succeed tt w
    end.

  Definition populate d obj x nm p :=
    chain (accept d x nm p) (fun _ =>
      chain (match methods (desc d) with
             | None => succeed tt | Some ds => install_table mo x obj ds
             end) (fun _ => chain (set_doc d x) (fun _ => succeed x))).

  Definition complete d obj nm p (candidate : option O) (err : option E) : effect W O E :=
    match candidate, err with
    | None, None => reject (fail m SilentCreate nm None)
    | None, Some e => fun w out after => out = Raised e /\ after = w
    | Some _, Some e => reject (fail m UnreportedCreate nm (Some e))
    | Some x, None => populate d obj x nm p
    end.

  (* On the common exit, release the spec name before releasing any
     failed candidate. Either release may run a finalizer. *)
  Definition finish obj candidate (out : api_result O E) w after :=
    exists mid, release obj (pending out) w mid /\
      match candidate, out with
      | Some x, Raised e => release x (Some e) mid after
      | _, _ => after = mid
      end.

  Definition build d spec v obj : effect W O E :=
    fun w out after => exists prepared ready, prepare d obj v w prepared ready /\
      match prepared with
      | Raised e => out = Raised e /\ release obj (Some e) ready after
      | Returned (nm,p) => exists candidate err made done,
          create d spec obj p ready candidate err made /\
          complete d obj nm p candidate err made out done /\
          finish obj candidate out done after
      end.

  Definition multi d spec v :=
    chain (begin_init d) (fun _ => chain (read_spec spec) (build d spec v)).

  Lemma complete_returns d obj nm p candidate err w x after :
    complete d obj nm p candidate err w (Returned x) after ->
    candidate = Some x /\ err = None.
  Proof.
    destruct candidate as [y|], err as [e|]; simpl.
    - intros [bad [H _]]. discriminate.
    - unfold populate. intros H.
      do 3 (apply chain_returned in H; destruct H as [_ [? [_ H]]]).
      destruct H as [Heq _]. injection Heq as ->. auto.
    - intros [H _]. discriminate.
    - intros [e [H _]]. discriminate.
  Qed.

  Lemma nonmodule d x nm p w after :
    modules mm w x = None -> accept d x nm p w (Returned tt) after ->
    requires_module (desc d) = false /\ has_exec p = false /\ after = w.
  Proof.
    intros Hnone. unfold accept. rewrite Hnone.
    destruct (requires_module (desc d)); [intros [e [H _]]; discriminate|].
    destruct (has_exec p); [intros [e [H _]]; discriminate|].
    intros [_ ->]. auto.
  Qed.
End Creation.
