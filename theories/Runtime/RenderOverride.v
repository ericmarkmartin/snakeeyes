From Stdlib Require Import ZArith Lia Ascii String ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Objects Attributes
  Methods MethodProbe MethodArithmetic Text Codecs Representation MethodRender RenderASCII.
Require SnakeEyes.Runtime.Metadata.

(* Descriptor 5 installs a function in class 2 while its getter is
   running, then raises. The receiver's own fields are decoys. *)
Inductive render_failure := LookupError | BodyError | ReturnTypeError | Stale.
Inductive callback_mode := GiveText | Throw | GiveObject.
Inductive render_event :=
| Signals
| Enter (slot : textual_slot)
| ReplaceThenRaise
| Clear (err : render_failure)
| Default
| Call (f : nat) (args : list nat)
| DropTarget (err : option render_failure)
| Leave (slot : textual_slot) (err : option render_failure)
| Reject (obj : nat)
| Release (obj : nat) (err : option render_failure).

Record render_world := RenderWorld {
  mode : callback_mode;
  installed : bool;
  history : list render_event
}.

Definition start m := RenderWorld m false [].
Definition emit w e := RenderWorld (mode w)
  (match e with ReplaceThenRaise => true | _ => installed w end) (history w ++ [e]).
Definition plain (cls : nat) k := ObjectRecord cls k ∅ [].
Definition fields (obj : object_record nat) repr other :=
  put_attribute
    (put_attribute
      (put_attribute (put_attribute obj (text_name ReprMethod) repr)
        (text_name StringMethod) other) bytes_name other) format_name other.
Definition render_graph w : object_heap nat :=
  <[4 := Some (fields (plain 2 Ordinary) 12 12)]>
  (<[2 := Some (fields (plain 0 (ClassBases [1])) (if installed w then 6 else 5) 5)]>
  (<[1 := Some (plain 0 (ClassBases []))]>
  (<[0 := Some (plain 0 (ClassBases [1]))]>
    (gset_to_gmap (Some (plain 1 Ordinary)) ({[5;6;7;8;9;10;12]} : gset nat))))).

Definition render_attrs : attribute_model render_world nat unit render_failure := {|
  graph := render_graph;
  ancestors := λ _ cls, match cls with 1 => [] | _ => [1] end;
  descriptor := λ _ _, DescriptorSlots (Some tt) None;
  plain_name := λ _ _ _, None;
  invoke_get := λ _ d x w out after,
    out = Raised (match d,x with 5,4 => LookupError | _,_ => Stale end) ∧
    after = emit w ReplaceThenRaise;
  invoke_set := λ _ _ _ _ _ _ _, False;
  no_field := λ _ _ _ _ _, False;
  change_field := λ _ _ _ _ _ _, False;
  drop_replaced := λ _ _ _, False;
  general_read := λ _ _ _ _ _, False;
  general_write := λ _ _ _ _ _ _, False
|}.

Definition callback_answer m : api_result nat render_failure :=
  match m with GiveText => Returned 8 | Throw => Raised BodyError | GiveObject => Returned 9 end.

Definition render_methods : method_model render_world nat unit render_failure := {|
  method_attrs := render_attrs;
  direct_plan := λ _ d _, match d with 6 => Some FunctionDescriptor | _ => None end;
  call_function := λ f args w out after,
    out = match f,args with 6,[4] => callback_answer (mode w) | _,_ => Raised Stale end ∧
    after = emit w (Call f args);
  drop_target := λ _ err w after, after = emit w (DropTarget err)
|}.

(* Object 7 is a representative default string. The trace relies only
   on its type, not on how the implementation formats an address. *)
Definition render_text : text_model render_world nat render_failure := {|
  payload := λ _ x, match x with
    | 7 => Some (Metadata.ascii "<Device object at 0x4>"%string)
    | 8 => Some (Metadata.ascii "updated"%string)
    | 10 => Some []
    | _ => None end;
  exact_string := λ _ x, match x with 7 | 8 | 10 => true | _ => false end;
  utf8_cache := λ _ _, None;
  utf8_cache_plain := ltac:(intros; discriminate);
  make_text := λ _ _ _ _, False; fail_text := λ _ _ _ _, False;
  xid_start := λ _, false; xid_continue := λ _, false
|}.

Definition render_codecs : codec_model render_world nat render_failure := {|
  strings := render_text;
  buffer := λ _ _ _, None; strict_handler := λ _ _ _, False;
  encode_effect := λ _ _ _ _ _ _, False; decode_effect := λ _ _ _ _ _ _, False;
  copy_effect := λ _ _ _ _ _, False
|}.

Definition render_defaults : render_model render_world nat render_failure := {|
  codecs := render_codecs;
  check_signals := λ w out after, out = Returned tt ∧ after = emit w Signals;
  has_repr := λ _ _, true; has_str := λ _ _, true;
  exact_bytes := λ _ _, false; exact_integer := λ _ _, false;
  invoke_method := λ op _ w out after, op = DefaultRepr ∧ out = Returned 7 ∧ after = emit w Default;
  wrong_result := λ _ _ _ _ _, False; try_bytes := λ _ _ _ _, False;
  convert_buffer := λ _ _ _ _ _, False; ascii_copy := λ _ _ _ _ _, False;
  empty_spec := 10; empty_spec_valid := ltac:(intros; split; [done|constructor]);
  invalid_spec := λ _ _ _ _, False
|}.

Definition replacement : render_profile render_world nat unit render_failure := {|
  defaults := render_defaults; MethodRender.methods := render_methods;
  enter_display := λ slot w out after, out = Returned tt ∧ after = emit w (Enter slot);
  leave_display := λ slot err w after, after = emit w (Leave slot err);
  clear_lookup := λ e w after, after = emit w (Clear e);
  absent := λ _ _ _ _ _, False;
  type_error := λ _ obj w e after, e = ReturnTypeError ∧ after = emit w (Reject obj);
  release_answer := λ obj err w after, after = emit w (Release obj err)
|}.

Definition replacement_model := method_render replacement.


Definition entered slot w := emit (emit w Signals) (Enter slot).
Definition replaced slot m := emit (entered slot (start m)) ReplaceThenRaise.
Definition recovered m := emit (replaced ReprMethod m) (Clear LookupError).
Definition rendered m := emit (emit (recovered m) Default) (Leave ReprMethod None).
Definition propagated m := emit (replaced StringMethod m) (Leave StringMethod (Some LookupError)).

Lemma render_fields m :
  field_at (render_graph (start m)) 4 (text_name ReprMethod) = Some 12 /\
  find_special render_attrs (text_name ReprMethod) (start m) 4 = Some 5 /\
  field_at (render_graph (rendered m)) 4 (text_name ReprMethod) = Some 12 /\
  find_special render_attrs (text_name ReprMethod) (rendered m) 4 = Some 6.
Proof. by repeat split. Qed.

Lemma failing_getter w :
  effect_at (prepare_target render_methods 5 4) w (Raised LookupError) (emit w ReplaceThenRaise).
Proof.
  change (effect_at (chain (descriptor_value render_attrs 5 4)
    (λ f, succeed (Target f None))) w (Raised LookupError) (emit w ReplaceThenRaise)).
  apply chain_error_at. by intros.
Qed.

Lemma ascii_valid s : valid_text (Metadata.ascii s).
Proof.
  apply List.Forall_forall. intros n Hn.
  apply List.in_map_iff in Hn as (c & <- & _).
  unfold codepoint. pose proof (nat_ascii_bounded c). lia.
Qed.

Lemma default_string w : expected replacement_model ReprSlot w 7.
Proof.
  exists (Metadata.ascii "<Device object at 0x4>"%string). split; first done.
  apply ascii_valid.
Qed.

Lemma updated_string w : expected replacement_model ReprSlot w 8.
Proof.
  exists (Metadata.ascii "updated"%string). split; first done.
  apply ascii_valid.
Qed.

Lemma first_repr m :
  effect_at (render replacement_model Repr (Some 4)) (start m) (Returned 7) (rendered m).
Proof.
  apply (repr_lookup_error_at replacement 4 (start m) (emit (start m) Signals)
    (entered ReprMethod (start m)) 5 LookupError (replaced ReprMethod m)
    (recovered m) 7 (emit (recovered m) Default)).
  - by intros.
  - done.
  - by intros.
  - done.
  - apply failing_getter.
  - by intros.
  - intros out after. split; [by intros [_ H]|by intros H].
  - by intros.
  - apply default_string.
Qed.

Lemma first_str m :
  effect_at (render replacement_model Str (Some 4)) (start m) (Raised LookupError) (propagated m).
Proof.
  apply (str_lookup_error_at replacement 4 (start m) (emit (start m) Signals)
    (entered StringMethod (start m)) 5 LookupError (replaced StringMethod m)).
  - by intros.
  - done.
  - done.
  - by intros.
  - done.
  - apply failing_getter.
  - by intros.
Qed.


Definition second_entry m := entered ReprMethod (rendered m).
Definition called m := emit (second_entry m) (Call 6 [4]).
Definition dropped m := emit (called m) (DropTarget (pending (callback_answer m))).
Definition left m := emit (dropped m) (Leave ReprMethod (pending (callback_answer m))).

Lemma installed_slot m :
  effect_at (text_method replacement ReprMethod 4) (emit (rendered m) Signals)
    (callback_answer m) (left m).
Proof.
  apply (guarded_at _ _ _ _ (second_entry m) _ (dropped m)); [by intros| |by intros].
  intros out after. rewrite /text_probe
    (probe_direct (MethodRender.methods replacement) (text_name ReprMethod)
      (invoke_empty (MethodRender.methods replacement)) (unresolved replacement ReprMethod)
      4 (second_entry m) 6 (Target 6 (Some 4)) ltac:(done) ltac:(done)).
  apply (cleanup_at _ _ _ _ _ (called m)); by intros.
Qed.

Definition second_answer m : api_result nat render_failure :=
  match m with GiveText => Returned 8 | Throw => Raised BodyError | GiveObject => Raised ReturnTypeError end.
Definition second_world m :=
  match m with
  | GiveObject => emit (emit (left m) (Reject 9)) (Release 9 (Some ReturnTypeError))
  | _ => left m
  end.

Lemma wrong_type w :
  ~ expected replacement_model ReprSlot w 9.
Proof. intros (s & Hpayload & _). discriminate. Qed.

Lemma second_repr m :
  effect_at (render replacement_model Repr (Some 4))
    (rendered m) (second_answer m) (second_world m).
Proof.
  apply (selected_at replacement ReprMethod _ _ (emit (rendered m) Signals)); first by intros.
  change (effect_at (checked_call replacement_model ReprSlot 4) (emit (rendered m) Signals)
    (second_answer m) (second_world m)).
  destruct m.
  - apply return_checked; [apply installed_slot|apply updated_string].
  - apply (chain_error_at (text_method replacement ReprMethod 4)
      (validate replacement_model ReprSlot)). apply installed_slot.
  - intros out after.
    change (chain (text_method replacement ReprMethod 4) (validate replacement_model ReprSlot)
      (emit (rendered GiveObject) Signals) out after <->
      out = second_answer GiveObject /\ after = second_world GiveObject).
    rewrite (chain_at _ _ 9 _ _ (installed_slot GiveObject))
      (invalid_answer replacement _ _ _ (wrong_type _)).
    split.
    + intros (e & mid & -> & [-> ->] & ->). done.
    + intros [-> ->]. by exists ReturnTypeError, (emit (left GiveObject) (Reject 9)).
Qed.


Lemma first_special args m :
  effect_at (selected_call (bound_methods replacement) args 5 4)
    (start m) (Raised LookupError) (emit (start m) ReplaceThenRaise).
Proof. apply chain_error_at. apply failing_getter. Qed.

Lemma first_probe m :
  effect_at (bytes_probe replacement 4)
    (start m) (Raised LookupError) (emit (start m) ReplaceThenRaise).
Proof.
  intros out after. rewrite /bytes_probe.
  assert (Hlookup : find_special (method_attrs (MethodRender.methods replacement))
    bytes_name (start m) 4 = Some 5) by done.
  rewrite Hlookup. apply chain_error_at. apply first_special.
Qed.

Lemma first_bytes m :
  effect_at (render replacement_model AsBytes (Some 4))
    (start m) (Raised LookupError) (emit (start m) ReplaceThenRaise).
Proof.
  intros out after. split.
  - intros (r & mid & Hprobe & Hrest). apply (first_probe m) in Hprobe as [-> ->]. done.
  - intros H. exists (Raised LookupError), (emit (start m) ReplaceThenRaise).
    split; last done. by apply (first_probe m).
Qed.

Lemma first_format m :
  effect_at (format_call replacement_model 4 None)
    (start m) (Raised LookupError) (emit (start m) ReplaceThenRaise).
Proof.
  apply (chain_error_at (selected_call (bound_methods replacement) [10] 5 4)
    (validate replacement_model (FormatMethod 10))).
  apply first_special.
Qed.

Lemma first_ascii m :
  effect_at (render replacement_model Ascii (Some 4)) (start m) (Returned 7) (rendered m).
Proof.
  intros out after. split.
  - intros Hstep. inversion Hstep as [e next Hrepr | obj s mid r next Hrepr Hview Hescape]; subst.
    + apply first_repr in Hrepr as [Hbad _]. discriminate.
    + apply first_repr in Hrepr as [Heq ->]. injection Heq as ->.
      destruct Hview as [Hpayload _].
      change (Some (Metadata.ascii "<Device object at 0x4>"%string) = Some s) in Hpayload.
      injection Hpayload as <-. done.
  - intros [-> ->]. apply (EscapeRepr _ _ _ 7
      (Metadata.ascii "<Device object at 0x4>"%string) (rendered m)).
    + by apply first_repr.
    + split; [done|apply ascii_valid].
    + done.
Qed.


Definition first_answer op : api_result nat render_failure :=
  match op with Repr | Ascii => Returned 7 | Str | AsBytes => Raised LookupError end.
Definition first_world op m :=
  match op with
  | Repr | Ascii => rendered m
  | Str => propagated m
  | AsBytes => emit (start m) ReplaceThenRaise
  end.

Lemma first_operation op m :
  effect_at (render replacement_model op (Some 4)) (start m) (first_answer op) (first_world op m).
Proof.
  destruct op; [apply first_repr|apply first_str|apply first_ascii|apply first_bytes].
Qed.

Definition final_world m :=
  emit (second_world m) (Release 7 (pending (second_answer m))).

Lemma repr_twice m :
  let repr := render replacement_model Repr (Some 4) in
  effect_at (chain repr (λ tmp, cleanup (release_answer replacement) tmp repr))
    (start m) (second_answer m) (final_world m).
Proof.
  intros repr. apply (chain_success_at _ _ 7 _ (rendered m)); first by apply first_repr.
  apply (cleanup_at _ _ _ _ _ (second_world m)); [apply second_repr|by intros].
Qed.
