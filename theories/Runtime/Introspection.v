From Stdlib Require Import List ZArith ssreflect.
From Stdlib.Sorting Require Import Permutation.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Dispatch Effects OnError Methods Indexed Mutation Text StringBuffers.

Definition dir_key : text := [95%Z;95%Z;100%Z;105%Z;114%Z;95%Z;95%Z].

Record dir_model (W Id Slot E : Type) `{Countable Id} := {
  methods : method_model W Id Slot E;
  missing_dir : Id -> W -> E -> W -> Prop;
  current_locals : effect W Id E;
  mapping_keys : Id -> effect W Id E;
  as_list : Id -> effect W Id E;
  arrays : array_model W Id E;
  bad_keys : Id -> W -> E -> W -> Prop;
  sort : Id -> effect W unit E;
  drop : Id -> option E -> W -> W -> Prop
}.
Arguments dir_model _ _ _ _ {_ _}.
Arguments methods {W Id Slot E _ _} _.
Arguments missing_dir {W Id Slot E _ _} _.
Arguments current_locals {W Id Slot E _ _} _.
Arguments mapping_keys {W Id Slot E _ _} _.
Arguments as_list {W Id Slot E _ _} _.
Arguments arrays {W Id Slot E _ _} _.
Arguments bad_keys {W Id Slot E _ _} _.
Arguments sort {W Id Slot E _ _} _.
Arguments drop {W Id Slot E _ _} _.

Section Directory.
  Context {W Slot E : Type} `{Countable Id}.
  Variable m : dir_model W Id Slot E.

  Definition invoke_dir :=
    special_call (methods m) dir_key (missing_dir m) [].

  (* The locals and __dir__ paths acquire different temporaries. Either
     release may call back, so read the list at the later world. *)
  Definition names (arg : option Id) :=
    match arg with
    | None => chain (current_locals m) (fun x => cleanup (drop m) x (mapping_keys m x))
    | Some x => chain (invoke_dir x) (fun y => cleanup (drop m) y (as_list m y))
    end.

  Definition sorted_names x : effect W Id E :=
    fun w =>
      match contents (arrays m) ListPayload w x with
      | None => Effects.reject (bad_keys m x) w
      | Some items =>
          chain (order_call (arrays m) (sort m) SortList x items) (fun _ => succeed x) w
      end.

  Definition directory arg :=
    chain (names arg) (fun x => on_error (drop m) x (sorted_names x)).

  Lemma missing_method x w out after :
    find_special (method_attrs (methods m)) dir_key w x = None ->
    directory (Some x) w out after ->
    exists e, out = Raised e /\ missing_dir m x w e after.
  Proof.
    intros Hnone ([list|e] & mid & Hnames & Hafter);
      destruct Hnames as ([y|err] & first & Hdir & Hnext);
      destruct (missing_slot Hnone Hdir) as [raised [Heq Herr]]; try discriminate.
    all: destruct Hnext as [He Hmid]; try discriminate.
    destruct Hafter as [Hout Hlast]. exists e. split; first done.
    by replace e with raised by congruence; replace after with first by congruence.
  Qed.

  Lemma success_permutation arg w x after :
    directory arg w (Returned x) after ->
    exists before entries result, names arg w (Returned x) before /\
      contents (arrays m) ListPayload before x = Some entries /\
      sort m x before (Returned tt) after /\ Permutation entries result /\
      contents (arrays m) ListPayload after x = Some result.
  Proof.
    rewrite /directory chain_returned. intros (lst & before & Hnames & Hdone).
    rewrite keep_success /sorted_names in Hdone.
    destruct (contents (arrays m) ListPayload before lst) as [entries|] eqn:Hitems;
      last by destruct Hdone as [err [Hbad _]].
    apply chain_returned in Hdone as ([] & mid & Hsort & Heq & ->). injection Heq as ->.
    inversion Hsort; subst; try discriminate. eauto 10.
  Qed.

  Lemma failed_sort arg w e after :
    directory arg w (Raised e) after ->
    names arg w (Raised e) after \/
    exists x before mid, names arg w (Returned x) before /\
      sorted_names x before (Raised e) mid /\ drop m x (Some e) mid after.
  Proof.
    rewrite /directory chain_raised.
    intros [Hfail|(x & before & Hnames & mid & Hsort & Hdrop)]; eauto 8.
  Qed.
End Directory.

(* These are CPython's diagnostic categories. A class with __call__
   still takes the generic diagnostic_suffix. Only GetFuncName unwraps methods. *)
Inductive function_info (O B : Type) :=
| MethodOf (f : O)
| PythonFunction (name : O)
| CFunction (address : B) (label : text)
| OtherObject (address : B) (class_name : text).
Arguments MethodOf {O B} _.
Arguments PythonFunction {O B} _.
Arguments CFunction {O B} _ _.
Arguments OtherObject {O B} _ _.

Definition diagnostic_suffix {O B} (info : function_info O B) : text :=
  match info with
  | OtherObject _ _ => [32%Z;111%Z;98%Z;106%Z;101%Z;99%Z;116%Z]
  | _ => [40%Z;41%Z]
  end.

Section Diagnostics.
  Context {W O B E : Type}.
  Variable strings : buffer_model W O B E.
  Variable inspect : W -> O -> function_info O B.

  Inductive function_name (w : W) : O -> api_result (B * text) E -> W -> Prop :=
  | Unwrap x f out after : inspect w x = MethodOf f ->
      function_name w f out after -> function_name w x out after
  | PythonName x name out after : inspect w x = PythonFunction name ->
      utf8_view strings name w out after -> function_name w x out after
  | NativeName x k label : inspect w x = CFunction k label ->
      function_name w x (Returned (k,label)) w
  | ClassName x k label : inspect w x = OtherObject k label ->
      function_name w x (Returned (k,label)) w.

  Lemma bound_name w x f out after :
    inspect w x = MethodOf f ->
    function_name w x out after <-> function_name w f out after.
  Proof.
    intros Hx. split; last by intros; eapply Unwrap; eassumption.
    intros Hname. inversion Hname; subst; congruence.
  Qed.

  Lemma python_name w x name out after :
    inspect w x = PythonFunction name -> function_name w x out after ->
    utf8_view strings name w out after.
  Proof. intros Hx Hname. inversion Hname; subst; congruence. Qed.

  Lemma other_name w x k label out after :
    inspect w x = OtherObject k label -> function_name w x out after ->
    out = Returned (k,label) /\ after = w.
  Proof. intros Hx Hname. inversion Hname; subst; split; congruence. Qed.
End Diagnostics.
