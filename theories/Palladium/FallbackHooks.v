From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace ExceptionFilter
  Lookup Attributes Methods MethodArithmetic AttributeHook Interop.
From SnakeEyes.Palladium Require Import FallbackControl FallbackGraph.

(* A specialization of ordinary attribute hooks to two function
   descriptors. Dropping the temporary references is unobservable
   in the public world. The error filter's cleanup stays effectful. *)
Section Hooks.
  Context {W Slot E : Type} `{Countable Id}.
  Variable attrs : attribute_model W Id Slot E.
  Variable reject : Id.
  Local Notation field := (find_special attrs).

  Definition select_hooks w (_ : unit) (raw : list Id) :=
    match raw with
    | [x;_] =>
        (default reject (field getattribute_name w x), field getattr_name w x)
    | _ => (reject,None)
    end.

  Lemma hooks_live :
    (∀ w, live (graph attrs w) reject) ->
    fallback_live (graph attrs) select_hooks tt.
  Proof.
    intros Hrej w raw Hclosed _.
    have Hfield key x f : field key w x = Some f -> live (graph attrs w) f
      by apply class_field_live.
    unfold select_hooks, selected_refs. destruct raw as [|x [|n [|y rest]]];
      try by constructor; [apply Hrej|constructor].
    cbn [fst snd]. constructor.
    - destruct (field getattribute_name w x) as [f|] eqn:Hlookup; last apply Hrej.
      by apply (Hfield _ _ _ Hlookup).
    - destruct (field getattr_name w x) as [g|] eqn:Hlookup; last done.
      constructor; [by apply (Hfield _ _ _ Hlookup)|done].
  Qed.

  Variable base : lookup_model W Id E.
  Variable calls : positional W Id E.
  Local Notation matches := (is_missing base Attribute).
  Local Notation clear := (clear_missing base).
  Local Notation fallback := (fallback_action select_hooks matches clear calls).

  Definition direct_hooks : method_model W Id Slot E := {|
    method_attrs := attrs;
    direct_plan := λ _ _ _, Some FunctionDescriptor;
    call_function := calls;
    drop_target := λ _ _ w t, t = w
  |}.

  Definition function_hooks : attribute_hooks W Id Slot E := {|
    hook_methods := direct_hooks;
    default_wrapper := λ _ _, false;
    default_probe := λ x n, catch_missing matches clear (generic_get attrs x n);
    missing_primary := λ x, calls reject [x];
    release_hook := λ _ _ w t, t = w
  |}.
  Local Notation invoke d x n := (selected_call direct_hooks [n] d x).

  Lemma direct_hook d x n w r t :
    live (graph attrs w) x -> invoke d x n w r t <-> calls d [x;n] w r t.
  Proof.
    intros [c Hx]. unfold object_at in Hx.
    have Hprepare : effect_at (prepare_target direct_hooks d x) w
        (Returned (Target d (Some x))) w.
    { intros out u. unfold prepare_target, direct_target.
      cbn [direct_plan direct_hooks method_attrs]. by rewrite Hx. }
    rewrite /selected_call (chain_at _ _ _ _ _ Hprepare) /cleanup. split.
    - by intros (u & Hcall & ->).
    - intros Hcall. by exists t.
  Qed.

  Lemma custom_hit x n w f r t :
    field getattribute_name w x = Some f -> live (graph attrs w) x ->
    primary_probe function_hooks base x n w r t <->
      catch_missing matches clear (calls f [x;n]) w r t.
  Proof.
    intros Hp Hx. rewrite (primary_custom function_hooks base x n w f Hp eq_refl) /custom_primary.
    have Hrun out u : cleanup (release_hook function_hooks) f
        (invoke f x n) w out u <-> calls f [x;n] w out u.
    { rewrite -(direct_hook f x n w _ _ Hx) /cleanup. split.
      - by intros (z & Hcall & ->).
      - intros Hcall. by exists u. }
    destruct r as [[v|]|e].
    - rewrite !capture_found. apply Hrun.
    - rewrite !capture_absent. split; intros (err & u & Hcall & Hmatch & Hclear);
        exists err,u; split; [by apply Hrun|done|by apply Hrun|done].
    - rewrite !capture_error. apply and_iff_compat_r, Hrun.
  Qed.

  (* A fallback is captured in w but bound only after cleanup.
     The caller must retain the receiver into that later world.
     The original class lookup need not remain true there. *)
  Theorem fallback_hook x n w f r t :
    field getattribute_name w x = Some f ->
    live (graph attrs w) x ->
    (∀ d e mid u, field getattr_name w x = Some d ->
      calls f [x;n] w (Raised e) mid -> matches e = true -> clear e mid u ->
      live (graph attrs u) x) ->
    fallback tt [x;n] w r t <-> hook_read function_hooks base x n w r t.
  Proof.
    intros Hp Hx Hkeep. destruct (field getattr_name w x) as [d|] eqn:Hd.
    - have Hchoice : select_hooks w tt [x;n] = (f,Some d)
        by rewrite /select_hooks Hp Hd.
      rewrite (filter_fallback _ _ _ _ _ _ _ _ _ _ _ Hchoice).
      unfold hook_read. cbn [hook_methods function_hooks method_attrs direct_hooks].
      rewrite Hd /cleanup /read_captured.
      have Hfall u reply : catch_missing matches clear (calls f [x;n]) w reply u ->
        match reply with
        | Returned (Some v) => succeed v u r t <-> use_fallback function_hooks d x n (Some v) u r t
        | Returned None => calls d [x;n] u r t <-> use_fallback function_hooks d x n None u r t
        | Raised _ => True
        end.
      { destruct reply as [[v|]|e]; try done. intros Habsent%capture_absent.
        destruct Habsent as (e & mid & Hcall & Hmatch & Hclear).
        symmetry. exact (direct_hook _ _ _ _ _ _ (Hkeep d _ _ _ eq_refl Hcall Hmatch Hclear)). }
      split.
      + intros (reply & u & Hcall & Hnext). exists t. split; last done.
        exists reply,u. split; first by apply (custom_hit _ _ _ _ _ _ Hp Hx).
        specialize (Hfall u reply Hcall). destruct reply as [[v|]|e]; [by apply Hfall|by apply Hfall|done].
      + intros (z & (reply & u & Hcall & Hnext) & ->).
        apply (custom_hit _ _ _ _ _ _ Hp Hx) in Hcall.
        exists reply,u. split; first done.
        specialize (Hfall u reply Hcall). destruct reply as [[v|]|e]; [by apply Hfall|by apply Hfall|done].
    - have Hchoice : select_hooks w tt [x;n] = (f,None) by rewrite /select_hooks Hp Hd.
      rewrite (no_backup _ _ _ _ _ _ _ _ _ _ Hchoice).
      unfold hook_read, no_hook, invoke_or. cbn [hook_methods function_hooks method_attrs direct_hooks].
      rewrite Hd Hp. symmetry. by apply direct_hook.
  Qed.
End Hooks.
