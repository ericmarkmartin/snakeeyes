From Stdlib Require Import String ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Guarded Methods MethodProbe
  MethodArithmetic Text Codecs Representation.
Require SnakeEyes.Runtime.Metadata.

Inductive textual_slot := ReprMethod | StringMethod.
Definition method_request {Id} slot : render_method Id :=
  match slot with ReprMethod => ReprSlot | StringMethod => StrSlot end.
Definition text_name slot :=
  Metadata.ascii (match slot with ReprMethod => "__repr__" | StringMethod => "__str__" end)%string.
Definition format_name := Metadata.ascii "__format__"%string.
Definition bytes_name := Metadata.ascii "__bytes__"%string.

(* This profile selects CPython's generic Python-method slots. Built-in
   types with a custom native slot can use render_model directly. *)
Record render_profile (W Id Slot E : Type) `{Countable Id} := {
  defaults : render_model W Id E;
  methods : method_model W Id Slot E;
  enter_display : textual_slot -> effect W unit E;
  leave_display : textual_slot -> option E -> W -> W -> Prop;
  clear_lookup : E -> W -> W -> Prop;
  absent : render_method Id -> Id -> W -> E -> W -> Prop;
  type_error : render_method Id -> Id -> W -> E -> W -> Prop;
  release_answer : Id -> option E -> W -> W -> Prop
}.
Arguments render_profile _ _ _ _ {_ _}.
Arguments defaults {W Id Slot E _ _} _.
Arguments methods {W Id Slot E _ _} _.
Arguments enter_display {W Id Slot E _ _} _.
Arguments leave_display {W Id Slot E _ _} _.
Arguments clear_lookup {W Id Slot E _ _} _.
Arguments absent {W Id Slot E _ _} _.
Arguments type_error {W Id Slot E _ _} _.
Arguments release_answer {W Id Slot E _ _} _.

Inductive display_route := ExactText | FallbackRepr | DefaultText | InvokeText (slot : textual_slot).

Inductive format_route := BadSpec | KeepString | IntegerString | InvokeFormat.

Section Rendering.
  Context {W Slot E : Type} `{Countable Id}.
  Variable profile : render_profile W Id Slot E.
  Local Notation model := (defaults profile).
  Local Notation m := (methods profile).

  (* slot_tp_repr clears a descriptor binding error and falls back to
     the default text in the resulting world. slot_tp_str propagates
     the error. A body failure propagates from both operations. *)
  Definition unresolved slot x (error : option E) : effect W Id E :=
    match slot, error with
    | ReprMethod, None => invoke_method model DefaultRepr x
    | ReprMethod, Some e => λ w out after, exists mid, clear_lookup profile e w mid /\
        invoke_method model DefaultRepr x mid out after
    | StringMethod, None => reject (absent profile StrSlot x)
    | StringMethod, Some e => λ w out after, out = Raised e /\ after = w
    end.

  Definition text_probe slot :=
    probe_method m (text_name slot) (invoke_empty m) (unresolved slot).

  Definition text_method slot x :=
    with_guard (enter_display profile slot) (leave_display profile slot) (text_probe slot x).

  (* _PyObject_LookupSpecial binds the descriptor before the call.
     The optimized direct plan used by lookup_maybe_method is disabled
     for these two paths. *)
  Definition bound_methods : method_model W Id Slot E :=
    {| method_attrs := method_attrs m; direct_plan := λ _ _ _, None;
       call_function := call_function m; drop_target := drop_target m |}.

  Definition required_method op key :=
    invoke_or bound_methods key (λ x, reject (absent profile op x)).

  Definition bytes_probe x : effect W (option Id) E :=
    λ w, match find_special (method_attrs m) bytes_name w x with
    | None => succeed None w
    | Some d => chain (selected_call bound_methods [] d x) (λ obj, succeed (Some obj)) w
    end.

  Definition display_method op x : effect W Id E :=
    match op with
    | ReprSlot => text_method ReprMethod x
    | StrSlot => text_method StringMethod x
    | DefaultRepr => invoke_method model DefaultRepr x
    | BytesMethod => required_method BytesMethod bytes_name x []
    | FormatMethod spec => required_method op format_name x [spec]
    end.

  Definition discard_invalid op obj w e after :=
    exists mid, type_error profile op obj w e mid /\ release_answer profile obj (Some e) mid after.

  Definition method_render : render_model W Id E :=
    {| codecs := codecs model; check_signals := check_signals model;
       has_repr := has_repr model; has_str := has_str model;
       exact_bytes := exact_bytes model; exact_integer := exact_integer model;
       invoke_method := display_method; wrong_result := discard_invalid;
       try_bytes := bytes_probe; convert_buffer := convert_buffer model;
       ascii_copy := ascii_copy model; empty_spec := empty_spec model;
       empty_spec_valid := empty_spec_valid W Id E model; invalid_spec := invalid_spec model |}.

  Lemma failed_getter slot w x d e mid :
    find_special (method_attrs m) (text_name slot) w x = Some d ->
    effect_at (prepare_target m d x) w (Raised e) mid ->
    forall out after, text_probe slot x w out after <-> unresolved slot x (Some e) mid out after.
  Proof.
    intros Hread Hget.
    apply (probe_at m (text_name slot) (invoke_empty m) (unresolved slot) x w d (Raised e) mid Hread Hget).
  Qed.

  Lemma failed_body slot w x d t first e mid after :
    find_special (method_attrs m) (text_name slot) w x = Some d ->
    effect_at (prepare_target m d x) w (Returned t) first ->
    effect_at (invoke_target m [] t) first (Raised e) mid ->
    (forall last, drop_target m t (Some e) mid last <-> last = after) ->
    effect_at (text_probe slot x) w (Raised e) after.
  Proof.
    intros Hlookup Hget Hbody Hdrop out last. rewrite /text_probe
      (probe_at m (text_name slot) (invoke_empty m) (unresolved slot) x w d (Returned t) first Hlookup Hget).
    apply (cleanup_at _ _ _ _ _ mid); done.
  Qed.

  Lemma invalid_answer op obj w :
    ~ expected method_render op w obj ->
    forall out after, validate method_render op obj w out after <->
      exists e mid, out = Raised e /\ type_error profile op obj w e mid /\
        release_answer profile obj (Some e) mid after.
  Proof.
    intros Hbad out after. split.
    - intros Hvalidate. inversion Hvalidate as [Hgood|e next _ Hwrong]; subst; first contradiction.
      destruct Hwrong as (mid & Herr & Hdrop). by exists e, mid.
    - intros (e & mid & -> & Herr & Hdrop). apply Wrong; first done. by exists mid.
  Qed.

  Lemma valid_answer op obj w :
    expected method_render op w obj ->
    effect_at (validate method_render op obj) w (Returned obj) w.
  Proof.
    intros Hgood out after. split.
    - intros Hvalidate. inversion Hvalidate; subst; [done|contradiction].
    - intros [-> ->]. by apply Valid.
  Qed.

  Lemma no_bytes x w :
    find_special (method_attrs m) bytes_name w x = None ->
    effect_at (bytes_probe x) w (Returned None) w.
  Proof. intros Hread out after. by rewrite /bytes_probe Hread. Qed.

  Lemma bytes_failed x w d e after :
    find_special (method_attrs m) bytes_name w x = Some d ->
    bytes_probe x w (Raised e) after <-> selected_call bound_methods [] d x w (Raised e) after.
  Proof.
    intros Hread. rewrite /bytes_probe Hread chain_raised. split; last by left.
    intros [Hfail|(obj & mid & _ & Hbad & _)]; [done|discriminate].
  Qed.

  Definition display slot := match slot with ReprMethod => Repr | StringMethod => Str end.

  Definition select_display slot x w :=
    match slot with
    | ReprMethod => if has_repr model w x then InvokeText ReprMethod else DefaultText
    | StringMethod =>
        if exact_string (strings (codecs model)) w x then ExactText
        else if has_str model w x then InvokeText StringMethod else FallbackRepr
    end.

  Definition selected_display route x : effect W Id E :=
    match route with
    | ExactText => succeed x
    | FallbackRepr => repr_call method_render (Some x)
    | DefaultText => checked_call method_render DefaultRepr x
    | InvokeText slot => checked_call method_render (method_request slot) x
    end.

  Definition display_body slot x : effect W Id E :=
    λ w, selected_display (select_display slot x w) x w.

  Definition optional_body slot (obj : option Id) : effect W Id E :=
    match obj with
    | Some x => display_body slot x
    | None => build (strings (codecs model)) null_text
    end.

  Lemma after_signals slot obj w out after :
    render method_render (display slot) obj w out after <->
    chain (check_signals model) (λ _, optional_body slot obj) w out after.
  Proof.
    destruct slot, obj as [x|]; try done.
    all: split; intros [before [mid [Hs Hbody]]]; exists before,mid; split; first done.
    all: destruct before as [[]|e]; try done.
    all: cbn [repr_body str_body optional_body display_body select_display method_render
            has_repr has_str codecs] in *.
    all: unfold display_body, select_display in *.
    all: try by destruct (has_repr model mid x).
    all: by destruct (exact_string (strings (codecs model)) mid x), (has_str model mid x).
  Qed.

  Lemma return_checked op x w value mid :
    effect_at (invoke_method method_render op x) w (Returned value) mid ->
    expected method_render op mid value ->
    effect_at (checked_call method_render op x) w (Returned value) mid.
  Proof.
    intros Hreturned Hvalid.
    exact (chain_success_at _ _ value _ mid _ _ Hreturned (valid_answer _ _ _ Hvalid)).
  Qed.

  Lemma selected_at slot x w first answer next :
    effect_at (check_signals model) w (Returned tt) first ->
    effect_at (selected_display (select_display slot x first) x) first answer next ->
    effect_at (render method_render (display slot) (Some x)) w answer next.
  Proof.
    intros Hsignals Hchosen out after.
    rewrite after_signals (chain_at _ _ _ _ _ Hsignals). apply Hchosen.
  Qed.

  Lemma guarded_at slot x w before answer last after :
    effect_at (enter_display profile slot) w (Returned tt) before ->
    effect_at (text_probe slot x) before answer last ->
    (forall z, leave_display profile slot (pending answer) last z <-> z = after) ->
    effect_at (text_method slot x) w answer after.
  Proof.
    intros Henter Hprobe Hleave.
    apply (chain_success_at _ _ tt _ before); first done.
    apply (cleanup_at _ _ _ _ _ last); done.
  Qed.

  Lemma repr_lookup_error_at x w first before d e rejected cleared y last after :
    effect_at (check_signals model) w (Returned tt) first ->
    has_repr model first x = true ->
    effect_at (enter_display profile ReprMethod) first (Returned tt) before ->
    find_special (method_attrs m) (text_name ReprMethod) before x = Some d ->
    effect_at (prepare_target m d x) before (Raised e) rejected ->
    (forall z, clear_lookup profile e rejected z <-> z = cleared) ->
    effect_at (invoke_method model DefaultRepr x) cleared (Returned y) last ->
    (forall z, leave_display profile ReprMethod None last z <-> z = after) ->
    expected method_render ReprSlot after y ->
    effect_at (render method_render Repr (Some x)) w (Returned y) after.
  Proof.
    intros Hsignal Hroute Henter Hlookup Hget Hclear Hdefault Hleave Hvalid.
    apply (selected_at ReprMethod x w first); first done.
    rewrite /select_display Hroute.
    apply return_checked; last done.
    apply (guarded_at ReprMethod x first before _ last); [done| |done].
    intros out final. rewrite (failed_getter _ _ _ _ _ _ Hlookup Hget) /unresolved.
    split.
    - intros (mid & Hcleared & Hanswer). apply Hclear in Hcleared as ->. by apply Hdefault.
    - intros Hanswer. exists cleared. split; [by apply Hclear|by apply Hdefault].
  Qed.

  Lemma str_lookup_error_at x w first before d e rejected after :
    effect_at (check_signals model) w (Returned tt) first ->
    exact_string (strings (codecs model)) first x = false ->
    has_str model first x = true ->
    effect_at (enter_display profile StringMethod) first (Returned tt) before ->
    find_special (method_attrs m) (text_name StringMethod) before x = Some d ->
    effect_at (prepare_target m d x) before (Raised e) rejected ->
    (forall z, leave_display profile StringMethod (Some e) rejected z <-> z = after) ->
    effect_at (render method_render Str (Some x)) w (Raised e) after.
  Proof.
    intros Hsignal Hexact Hroute Henter Hlookup Hget Hleave.
    apply (selected_at StringMethod x w first); first done.
    rewrite /select_display Hexact Hroute.
    apply (chain_error_at (text_method StringMethod x) (validate method_render StrSlot)).
    apply (guarded_at StringMethod x first before _ rejected); [done| |done].
    intros out final. by rewrite (failed_getter _ _ _ _ _ _ Hlookup Hget).
  Qed.

  Definition spec_object (arg : option Id) :=
    match arg with Some s => s | None => empty_spec model end.

  Definition empty_route x w :=
    if exact_string (strings (codecs model)) w x then KeepString
    else if exact_integer model w x then IntegerString else InvokeFormat.

  Definition select_format x arg w :=
    match arg with
    | None => empty_route x w
    | Some s =>
        match payload (strings (codecs model)) w s with
        | None => BadSpec
        | Some [] => empty_route x w
        | Some (_ :: _) => InvokeFormat
        end
    end.

  Definition selected_format route x arg : effect W Id E :=
    match route with
    | BadSpec => reject (invalid_spec model (spec_object arg))
    | KeepString => succeed x
    | IntegerString => render method_render Str (Some x)
    | InvokeFormat => checked_call method_render (FormatMethod (spec_object arg)) x
    end.

  Lemma route_format x arg w out after :
    format_call method_render x arg w out after <->
    selected_format (select_format x arg w) x arg w out after.
  Proof.
    rewrite /format_call /select_format. cbn [method_render codecs empty_spec invalid_spec].
    destruct arg as [s|].
    - destruct (payload (strings (codecs model)) w s) as [[|c rest]|]; try done.
      rewrite /format_body /empty_route. cbn [method_render codecs exact_integer].
      by destruct (exact_string (strings (codecs model)) w x), (exact_integer model w x).
    - rewrite /format_body /empty_route. cbn [method_render codecs exact_integer].
      by destruct (exact_string (strings (codecs model)) w x), (exact_integer model w x).
  Qed.
End Rendering.
