From Stdlib Require Import ZArith List.
Require SnakeEyes.Runtime.Effects.
From SnakeEyes.Runtime Require Import Result Names Dictionary Text Codecs Integral.
Import ListNotations.

Inductive module_field := ModuleName | ModuleFile | ModuleDoc | ModulePackage
  | ModuleLoader | ModuleSpec.
Inductive private_pointer := DefinitionPtr | StatePtr.
Inductive add_mode := Keep | TakeOnSuccess | TakeAlways.
Inductive module_problem := NotModule | NoMetadata (field : module_field)
  | BadMetadata (field : module_field) | NoValue | BadAddTarget.

Record module_data (O P : Type) := ModuleData {
  namespace_dict : O;
  definition : option P;
  state : option P
}.
Arguments ModuleData {O P} _ _ _.
Arguments namespace_dict {O P} _.
Arguments definition {O P} _.
Arguments state {O P} _.

(* The addresses of a native definition and per-module state are abstract.
   A pure metadata view is optional. Even looking up an interned key can
   call Python when the dictionary contains unusual keys. *)
Record module_model (W O P E : Type) := {
  modules : W -> O -> option (module_data O P);
  names : name_model W O E;
  codec_ops : codec_model W O E;
  int_ops : integral_model W O E;
  none_value : O;
  key_for : module_field -> O;
  plain_entries : W -> O -> option (module_field -> option O);
  make_module : O -> W -> api_result O E -> W -> Prop;
  fail_module : module_problem -> option E -> W -> E -> W -> Prop;
  release_value : O -> option E -> W -> W -> Prop;
  cache_utf8 : O -> W -> api_result text E -> W -> Prop;
  set_doc : O -> O -> W -> api_result unit E -> W -> Prop;
  type_input : W -> O -> Prop;
  ready_type : O -> W -> api_result text E -> W -> Prop
}.
Arguments modules {W O P E} _.
Arguments names {W O P E} _.
Arguments codec_ops {W O P E} _.
Arguments int_ops {W O P E} _.
Arguments none_value {W O P E} _.
Arguments key_for {W O P E} _.
Arguments plain_entries {W O P E} _.
Arguments make_module {W O P E} _.
Arguments fail_module {W O P E} _.
Arguments release_value {W O P E} _.
Arguments cache_utf8 {W O P E} _.
Arguments set_doc {W O P E} _.
Arguments type_input {W O P E} _.
Arguments ready_type {W O P E} _.

Definition consumes {E} mode (out : api_result unit E) :=
  match mode, out with
  | Keep, _ | TakeOnSuccess, Raised _ => false
  | _, _ => true
  end.

Definition indicator {T E} (out : api_result T E) :=
  Effects.pending out.

Section Modules.
  Context {W O P E : Type}.
  Variable model : module_model W O P E.
  Let strings := Codecs.strings (codec_ops model).
  Let ns := names model.

  Definition initial_fields name f :=
    match f with
    | ModuleName => Some name
    | ModuleFile => None
    | _ => Some (none_value model)
    end.

  Definition initialized w x name :=
    exists d, modules model w x = Some (ModuleData d None None) /\
      dictionary (dictionaries ns) w d /\ plain_entries model w d = Some (initial_fields name).

  Definition new_named name w out after :=
    make_module model name w out after /\
    match out with Returned x => initialized after x name | Raised _ => True end.

  Inductive new_module (bytes : text) (w : W) : api_result O E -> W -> Prop :=
  | CannotDecode e after :
      decode_call (codec_ops model) UTF8 None bytes w (Raised e) after ->
      new_module bytes w (Raised e) after
  | DecodedName name decoded out mid after :
      decode_call (codec_ops model) UTF8 None bytes w (Returned name) decoded ->
      new_named name decoded out mid ->
      release_value model name (indicator out) mid after ->
      (match out with
       | Returned x => initialized after x name /\
           exists s, string_view strings after name s /\ decode_relation (codec_ops model) w UTF8 None bytes s
       | Raised _ => True
       end) -> new_module bytes w out after.

  Definition read_entry d f w out after :=
    match plain_entries model w d with
    | Some fields => out = Returned (fields f) /\ after = w
    | None => lookup_value (dictionaries ns) d (key_for model f) w out after
    end.

  (* A failed dictionary lookup keeps its error. Absence and a stored
     non-string become errors. In the latter case the temporary result
     must be released before reporting the error. *)
  Inductive metadata (f : module_field) (x : O) (w : W) : api_result O E -> W -> Prop :=
  | InvalidModule e after : modules model w x = None ->
      fail_module model NotModule None w e after -> metadata f x w (Raised e) after
  | ProbeError m e after : modules model w x = Some m ->
      read_entry (namespace_dict m) f w (Raised e) after -> metadata f x w (Raised e) after
  | MissingEntry m mid e after : modules model w x = Some m ->
      read_entry (namespace_dict m) f w (Returned None) mid ->
      fail_module model (NoMetadata f) None mid e after -> metadata f x w (Raised e) after
  | WrongEntry m y mid dropped e after : modules model w x = Some m ->
      read_entry (namespace_dict m) f w (Returned (Some y)) mid ->
      payload strings mid y = None -> release_value model y None mid dropped ->
      fail_module model (BadMetadata f) None dropped e after -> metadata f x w (Raised e) after
  | TextEntry m y s after : modules model w x = Some m ->
      read_entry (namespace_dict m) f w (Returned (Some y)) after ->
      string_view strings after y s -> metadata f x w (Returned y) after.

  Lemma read_initialized_name x name w s out after :
    initialized w x name -> string_view strings w name s ->
    metadata ModuleName x w out after -> out = Returned name /\ after = w.
  Proof.
    intros (d & Hm & _ & Hfields) [Hstr _] Hread.
    destruct Hread; try congruence;
      match goal with
      | H : modules _ _ _ = Some ?m |- _ =>
          assert (m = ModuleData d None None) by congruence; subst m
      end;
      unfold read_entry in *; simpl in *; rewrite Hfields in *; simpl in *;
      intuition congruence.
  Qed.

  (* UTF-8 storage is owned by the metadata string. The C projection
     lends the encoded bytes and their terminator for a limited scope. *)
  Inductive metadata_bytes (f : module_field) (x : O) (w : W) : api_result text E -> W -> Prop :=
  | NoString e after : metadata f x w (Raised e) after -> metadata_bytes f x w (Raised e) after
  | EncodeString y s mid out after : metadata f x w (Returned y) mid ->
      string_view strings mid y s -> cache_utf8 model y mid out after ->
      (match out with Returned bytes => encode_relation (codec_ops model) mid UTF8 None y s bytes | Raised _ => True end) ->
      metadata_bytes f x w out after.

  Definition module_ptr which (m : module_data O P) :=
    match which with DefinitionPtr => definition m | StatePtr => state m end.

  Definition fail_status why pending w (out : api_result unit E) after :=
    exists e, out = Raised e /\ fail_module model why pending w e after.

  (* AddObjectRef checks the target before testing the value for NULL.
     A missing value on a valid module preserves an existing exception. *)
  Definition install x key value w pending out after :=
    match modules model w x with
    | None => fail_status BadAddTarget pending w out after
    | Some m =>
        match value with
        | Some y => name_write ns DictName (namespace_dict m) key (Some y) w out after
        | None =>
            match pending with
            | Some e => out = Raised e /\ after = w
            | None => fail_status NoValue None w out after
            end
        end
    end.

  Definition add mode x key value w pending out after :=
    exists mid, install x key value w pending out mid /\
      match consumes mode out, value with
      | true, Some y => release_value model y (indicator out) mid after
      | _, _ => after = mid
      end.

  Lemma add_null mode x key w m e out after :
    modules model w x = Some m -> add mode x key None w (Some e) out after ->
    out = Raised e /\ after = w.
  Proof.
    intros Hm [mid [Hi Hd]]. unfold install in Hi. rewrite Hm in Hi.
    destruct Hi as [-> ->]. destruct mode; simpl in *; auto.
  Qed.

  (* Dropping exactly the reference left over by the legacy add
     recovers the unconditional-consumption rule, including NULL. *)
  Lemma complete_legacy x key value w pending out mid after :
    add TakeOnSuccess x key value w pending out mid ->
    (match out, value with
     | Raised e, Some y => release_value model y (Some e) mid after
     | _, _ => after = mid
     end) ->
    add TakeAlways x key value w pending out after.
  Proof.
    intros [before [Hi Hd]] Hdrop. exists before. split; [exact Hi|].
    destruct out, value; simpl in *; subst; assumption || reflexivity.
  Qed.

  (* Constructors feed their result directly into the consuming API.
     A failed constructor passes a null argument and a pending error. *)
  Definition add_constant (build : W -> api_result O E -> W -> Prop) x key w out after :=
    exists value mid, build w value mid /\
      add TakeAlways x key (match value with Returned y => Some y | Raised _ => None end)
        mid (indicator value) out after.
  Definition add_integer n := add_constant (construct (int_ops model) MakeInt n).
  Definition add_string bytes := add_constant (decode_call (codec_ops model) UTF8 None bytes).

  Inductive add_type (x t : O) (w : W) : api_result unit E -> W -> Prop :=
  | CannotReady e after : ready_type model t w (Raised e) after -> add_type x t w (Raised e) after
  | TypeReady short mid out after : ready_type model t w (Returned short) mid ->
      add Keep x short (Some t) mid None out after -> add_type x t w out after.

  (* SetDocString uses attribute assignment and therefore can invoke
     a module subclass's setter. Adding to the dictionary bypasses it. *)
  Inductive document (x : O) (bytes : text) (w : W) : api_result unit E -> W -> Prop :=
  | BadDoc e after : decode_call (codec_ops model) UTF8 None bytes w (Raised e) after ->
      document x bytes w (Raised e) after
  | SetDoc y decoded mid out after :
      decode_call (codec_ops model) UTF8 None bytes w (Returned y) decoded ->
      set_doc model x y decoded out mid ->
      release_value model y (indicator out) mid after -> document x bytes w out after.
End Modules.
