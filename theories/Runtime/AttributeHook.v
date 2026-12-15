From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ExceptionFilter Attributes
  Methods MethodArithmetic Lookup FilteredLookup.

Definition getattribute_name : list Z :=
  [95; 95; 103; 101; 116; 97; 116; 116; 114; 105; 98; 117; 116; 101; 95; 95]%Z.
Definition getattr_name : list Z := [95; 95; 103; 101; 116; 97; 116; 116; 114; 95; 95]%Z.

(* The default getter can suppress a plain miss without constructing an
   exception. A general probe or descriptor path can run user code.
   Their contracts include any suppression and cleanup on those paths. *)
Section Generic.
  Context `{Countable Id} {W Slot E : Type}.
  Variable attrs : attribute_model W Id Slot E.
  Variable complex : Id -> Id -> effect W (option Id) E.
  Variable getter_probe : Slot -> Id -> Id -> effect W (option Id) E.

  Definition generic_probe_choice x name w :=
    match plain_name attrs w x name with
    | None => None
    | Some key => Some (read_route_at attrs w x key)
    end.

  Definition generic_probe_step (route : option (read_route Id Slot)) x name :=
    match route with
    | None => complex x name
    | Some (ReadValue y) => succeed (Some y)
    | Some (CallGetter d g) => getter_probe g d x
    | Some MissingAttribute => succeed None
    end.

  Definition generic_probe x name : effect W (option Id) E :=
    λ w, generic_probe_step (generic_probe_choice x name w) x name w.

  Lemma generic_probe_miss x name w key :
    plain_name attrs w x name = Some key ->
    read_route_at attrs w x key = MissingAttribute ->
    effect_at (generic_probe x name) w (Returned None) w.
  Proof.
    intros Hkey Hroute out after. by rewrite /generic_probe /generic_probe_choice Hkey Hroute.
  Qed.

  Lemma generic_probe_value x name w key value :
    plain_name attrs w x name = Some key ->
    read_route_at attrs w x key = ReadValue value ->
    effect_at (generic_probe x name) w (Returned (Some value)) w.
  Proof.
    intros Hkey Hroute out after. by rewrite /generic_probe /generic_probe_choice Hkey Hroute.
  Qed.
End Generic.

Record attribute_hooks (W Id Slot E : Type) `{Countable Id} := AttributeHooks {
  hook_methods : method_model W Id Slot E;
  default_wrapper : W -> Id -> bool;
  default_probe : Id -> Id -> effect W (option Id) E;
  missing_primary : Id -> effect W Id E;
  release_hook : Id -> option E -> W -> W -> Prop
}.
Arguments attribute_hooks _ _ _ _ {_ _}.
Arguments hook_methods {W Id Slot E _ _} _.
Arguments default_wrapper {W Id Slot E _ _} _.
Arguments default_probe {W Id Slot E _ _} _.
Arguments missing_primary {W Id Slot E _ _} _.
Arguments release_hook {W Id Slot E _ _} _.

Section Hooks.
  Context `{Countable Id} {W Slot E : Type}.
  Variable model : attribute_hooks W Id Slot E.
  Variable base : lookup_model W Id E.
  Local Notation methods := (hook_methods model).
  Local Notation field := (find_special (method_attrs methods)).
  Local Notation ordinary := (default_probe model).
  Local Notation drop := (release_hook model).
  Local Notation optional :=
    (catch_missing (is_missing base Attribute) (clear_missing base)).

  Definition no_hook x name :=
    invoke_or methods getattribute_name (missing_primary model) x [name].

  (* With a fallback installed, the custom primary descriptor is
     released before testing for AttributeError. A default wrapper can
     be released even before the direct storage probe starts. *)
  Definition custom_primary d x name :=
    optional (cleanup drop d (selected_call methods [name] d x)).

  Definition primary_probe x name : effect W (option Id) E := λ w,
    match field getattribute_name w x with
    | None => ordinary x name w
    | Some d => if default_wrapper model w d
      then λ out after, exists mid, drop d None w mid /\ ordinary x name mid out after
      else custom_primary d x name w
    end.

  Definition use_fallback d x name (hit : option Id) :=
    match hit with
    | Some value => succeed value
    | None => selected_call methods [name] d x
    end.

  Definition read_captured d x name :=
    chain (primary_probe x name) (use_fallback d x name).

  (* Capture the raw fallback before running the primary. Prepare its
     call target only on a miss, using the receiver in the new world. *)
  Definition hook_read x name : effect W Id E := λ w,
    match field getattr_name w x with
    | None => no_hook x name w
    | Some d => cleanup drop d (read_captured d x name) w
    end.

  Lemma no_fallback x name w :
    field getattr_name w x = None -> hook_read x name w = no_hook x name w.
  Proof. intros Hnone. by rewrite /hook_read Hnone. Qed.

  Lemma primary_custom x name w d :
    field getattribute_name w x = Some d -> default_wrapper model w d = false ->
    primary_probe x name w = custom_primary d x name w.
  Proof. intros Hfield Hcustom. by rewrite /primary_probe Hfield Hcustom. Qed.

  Lemma primary_missing x name w d e first mid next :
    field getattribute_name w x = Some d -> default_wrapper model w d = false ->
    effect_at (selected_call methods [name] d x) w (Raised e) first ->
    (forall after, drop d (Some e) first after <-> after = mid) ->
    is_missing base Attribute e = true ->
    (forall after, clear_missing base e mid after <-> after = next) ->
    effect_at (primary_probe x name) w (Returned None) next.
  Proof.
    intros Hfield Hcustom Hcall Hdrop Herror Hclear out after.
    rewrite (primary_custom _ _ _ _ Hfield Hcustom) /custom_primary /catch_missing.
    have Hstep : effect_at (optional_result (cleanup drop d
        (selected_call methods [name] d x))) w (Raised e) mid.
    { apply chain_error_at. by eapply cleanup_at; eassumption. }
    by rewrite (filter_at _ _ _ _ _ _ _ _ Hstep) /filter_result Herror Hclear.
  Qed.

  Lemma fallback_on_miss d x name w mid out after :
    field getattr_name w x = Some d ->
    effect_at (primary_probe x name) w (Returned None) mid ->
    hook_read x name w out after <->
      cleanup drop d (selected_call methods [name] d x) mid out after.
  Proof.
    intros Hfield Hprimary. rewrite /hook_read Hfield /cleanup /read_captured.
    split; intros (last & Hcall & Hdrop); exists last; split; try assumption.
    - by apply (chain_at _ _ _ _ _ Hprimary) in Hcall.
    - by rewrite (chain_at _ _ _ _ _ Hprimary).
  Qed.

  Lemma fallback_skipped d x name w value mid next :
    field getattr_name w x = Some d ->
    effect_at (primary_probe x name) w (Returned (Some value)) mid ->
    (forall after, drop d None mid after <-> after = next) ->
    effect_at (hook_read x name) w (Returned value) next.
  Proof.
    intros Hfield Hprimary Hdrop out after. rewrite /hook_read Hfield.
    eapply cleanup_at; last exact Hdrop.
    eapply chain_success_at; first exact Hprimary. by intros v final.
  Qed.

  Lemma fallback_skipped_error d x name w e mid next :
    field getattr_name w x = Some d ->
    effect_at (primary_probe x name) w (Raised e) mid ->
    (forall after, drop d (Some e) mid after <-> after = next) ->
    effect_at (hook_read x name) w (Raised e) next.
  Proof.
    intros Hfield Hprimary Hdrop out after. rewrite /hook_read Hfield.
    eapply cleanup_at; last exact Hdrop. by apply chain_error_at.
  Qed.

  (* Select this slot only where justified. Other objects retain their
     original lookup behavior, including optimized optional routes. *)
  Definition hook_lookups (installed : W -> Id -> bool) : lookup_model W Id E := {|
    get := λ kind x name w, match kind with
      | Attribute => if installed w x then hook_read x name w else get base Attribute x name w
      | Item => get base Item x name w
      end;
    direct_lookup := λ kind w x, match kind with
      | Attribute => if installed w x then None else direct_lookup base Attribute w x
      | Item => direct_lookup base Item w x
      end;
    is_missing := is_missing base;
    clear_missing := clear_missing base;
    discard_value := discard_value base;
    report := report base
  |}.

  Lemma optional_hook (installed : W -> Id -> bool) x name w out after :
    installed w x = true ->
    optional_lookup (hook_lookups installed) Attribute x name w out after <->
    optional (hook_read x name) w out after.
  Proof.
    intros Hslot. have Hdirect : direct_lookup (hook_lookups installed) Attribute w x = None.
    { by rewrite /hook_lookups /= Hslot. }
    rewrite (optional_slot _ _ _ _ _ _ _ Hdirect).
    rewrite /catch_missing /filter_exception /optional_result /chain /hook_lookups /= Hslot. done.
  Qed.
End Hooks.
