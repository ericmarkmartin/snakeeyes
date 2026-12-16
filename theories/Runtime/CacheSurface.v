From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects Lookup Dictionary Mutation Names Text
  Codecs Integral Modules Weakrefs ImportCache CacheProgram.

(* A cache can expose its public callback state alone or carry an
   explicit ledger of outstanding roots. The two views share all
   slot selection and service definitions. Unrelated operations have
   no transitions in these profiles. *)
Record surface (S W Id : Type) := Surface {
  state : W -> S;
  item : bool -> Id * Id -> effect W (option Id) Id;
  member : Id -> Id -> effect W (option Id) Id;
  truth_call : Id -> effect W bool Id;
  wait_call : Id -> effect W Id Id;
  dispose_step : Id -> option Id -> W -> W;
  trim_step : Id -> W -> W;
  spelling : W -> Id -> option text
}.
Arguments Surface {S W Id} _ _ _ _ _ _ _ _.
Arguments state {S W Id} _ _.
Arguments item {S W Id} _ _ _.
Arguments member {S W Id} _ _ _.
Arguments truth_call {S W Id} _ _.
Arguments wait_call {S W Id} _ _.
Arguments dispose_step {S W Id} _ _ _ _.
Arguments trim_step {S W Id} _ _ _.
Arguments spelling {S W Id} _ _ _.

Section Profile.
  Context {W S : Type} `{EqDecision Id}.
  Variable p : program S Id.
  Variable view : surface S W Id.
  Local Notation excluded := (λ _ _ _, False).

  (* Insertion also consults the table. It borrows the mapping,
     so it uses a different item operation and write capability. *)
  Definition lookup_for (read : Id * Id -> effect W (option Id) Id) : lookup_model W Id Id := {|
    Lookup.get := λ _ _ _,excluded;
    direct_lookup := λ kind w x, Some (λ key, match kind with
      | Attribute => member view key x w
      | Item => read (x,key) w
      end);
    is_missing := λ _ _,false;
    clear_missing := excluded;
    discard_value := excluded;
    report := excluded
  |}.

  Definition reads := lookup_for (item view false).

  Definition dict_for (dict : W -> Id -> Prop)
      (read : Id * Id -> effect W (option Id) Id) : dict_model W Id Id := {|
    dictionary := dict;
    lookup_value := λ d k, read (d,k);
    suppress_error := excluded
  |}.

  Definition dictionaries := dict_for (λ w x, exact p (state view w) x = true) (item view true).

  Local Definition writes : write_model W Id Id := {|
    is_unicode := λ _ _,False;
    is_dictionary := λ _ _,False;
    write_slots := λ _ _ _,false;
    write_effect := λ _ _ _ _,excluded
  |}.

  Definition fields_for (lookup : lookup_model W Id Id) (dict : dict_model W Id Id)
      (write : write_model W Id Id) : name_model W Id Id := {|
    lookups := lookup;
    Names.dictionaries := dict;
    Names.writes := write;
    decode := λ _ _,excluded;
    utf8_payload := excluded;
    release_name := excluded;
    legacy_slot := λ _ _ _,false;
    raw_get := λ _ _,excluded;
    raw_write := λ _ _ _,excluded
  |}.

  Definition fields := fields_for reads dictionaries writes.

  Definition strings_for (chars : W -> Id -> option text) : text_model W Id Id.
  Proof.
    refine {| Text.payload := chars;
      exact_string := λ _ _,false; utf8_cache := λ _ _,None;
      make_text := λ _,excluded; fail_text := λ _,excluded;
      xid_start := λ _,false; xid_continue := λ _,false |}.
    done.
  Defined.

  Definition codecs_for (chars : W -> Id -> option text)
      (strict : W -> codec -> option text -> Prop)
      (decode : codec -> option text -> text -> effect W Id Id) : codec_model W Id Id := {|
    Codecs.strings := strings_for chars;
    Codecs.buffer := λ _ _ _,None;
    strict_handler := strict;
    encode_effect := λ _ _ _,excluded;
    decode_effect := decode;
    copy_effect := λ _ _,excluded
  |}.

  Local Definition codecs := codecs_for (spelling view) excluded (λ _ _ _,excluded).

  Local Definition numbers : integral_model W Id Id := {|
    integer_payload := λ _ _,None;
    invoke_index := λ _,excluded;
    raise_integer := λ _,excluded;
    build_int := λ _,excluded;
    exact_integer := λ _ _,False;
    Integral.boolean := λ _,null_object p
  |}.

  Definition modules_for (ns : name_model W Id Id) (cm : codec_model W Id Id)
      (objects : W -> Id -> option (module_data Id unit))
      (entries : W -> Id -> option (module_field -> option Id))
      (make : Id -> effect W Id Id) : module_model W Id unit Id := {|
    Modules.modules := objects;
    names := ns;
    codec_ops := cm;
    int_ops := numbers;
    none_value := null_object p;
    key_for := λ _,spec_name p;
    plain_entries := entries;
    make_module := make;
    fail_module := λ _ _,excluded;
    release_value := λ obj err w after, after = dispose_step view obj err w;
    cache_utf8 := λ _,excluded;
    set_doc := λ _ _,excluded;
    type_input := λ _ _,False;
    ready_type := λ _,excluded
  |}.

  Definition modules := modules_for fields codecs (λ _ _,None) (λ _ _,None) (λ _,excluded).

  Local Definition weak : weak_model W Id Id := {|
    py_none := null_object p;
    weakly_referenceable := λ _ _,False;
    callable := λ _ _,False;
    weak_view := λ _ _,None;
    get_or_create := λ _ _ _,excluded;
    invalid_weakref := λ _ _,excluded
  |}.

  Definition cache_for (ops : module_model W Id unit Id) : cache W Id unit Id := {|
    module_ops := ops;
    weak_ops := weak;
    table := λ w, mapping p (state view w);
    exact_dict := λ w, exact p (state view w);
    same := λ x y, decide (x = y);
    initializing_key := flag_name p;
    truth := truth_call view;
    wait := wait_call view;
    trim := λ e w after, after = trim_step view e w;
    unretained := excluded
  |}.
  Definition profile := cache_for modules.
End Profile.
