From Stdlib Require Import String List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Result Effects OnError Text Metadata Codecs Lookup Dictionary Names
  Mutation Indexed Modules Calls FrameScopes ImportCache RelativeNames ImportLevel.
Require SnakeEyes.Runtime.Collections SnakeEyes.Runtime.DictMerge SnakeEyes.Runtime.Warnings.
Import ListNotations.
Local Open Scope Z_scope.

Definition deprecated := ascii
  ("PyImport_ImportModuleNoBlock() is deprecated and scheduled for " ++
   "removal in Python 3.15. Use PyImport_ImportModule() instead.")%string.

Record hooks (W A O P E : Type) := {
  engine : importer W O P E;
  frames : scopes W A O E;
  builtins_key : O;
  import_key : O;
  importlib_key : O;
  new_list : effect W O E;
  route : W -> O -> call_route;
  invoke_import : call_route -> O -> O -> O -> O -> O -> Z -> effect W O E;
  invoke_reload : O -> O -> effect W O E;
  key_error : O -> option E -> W -> E -> W -> Prop;
  warning_ops : Warnings.warning_model W O E;
  deprecation_warning : O
}.
Arguments engine {W A O P E} _.
Arguments frames {W A O P E} _.
Arguments builtins_key {W A O P E} _.
Arguments import_key {W A O P E} _.
Arguments importlib_key {W A O P E} _.
Arguments new_list {W A O P E} _.
Arguments route {W A O P E} _.
Arguments invoke_import {W A O P E} _.
Arguments invoke_reload {W A O P E} _.
Arguments key_error {W A O P E} _.
Arguments warning_ops {W A O P E} _.
Arguments deprecation_warning {W A O P E} _.

Section Hook.
  Context {W A O P E : Type}.
  Variable m : hooks W A O P E.
  Let reg := registry (resolution (engine m)).
  Let ops := module_ops reg.
  Let ns := names ops.
  Let env := frames m.
  Let storage := DictMerge.store (dicts env).
  Local Notation drop := (release_value ops).
  Local Notation drops := (release_all drop).

  Definition empty_from : effect W O E := fun w out after =>
    new_list m w out after /\
    match out with
    | Returned f => Collections.exact_array storage ListPayload after f = true /\
        contents (Collections.arrays storage) ListPayload after f = Some []
    | Raised _ => True
    end.

  Definition fake_globals b : effect W O E :=
    chain (FrameScopes.new_dict env) (fun g =>
      on_error drop g (chain (write_call (writes ns) DictWrite g (builtins_key m) (Some b))
        (fun _ => succeed g))).

  Definition environment : effect W (O * O) E := fun w =>
    match FrameScopes.lookup env Globals w with
    | Some g =>
        let read := get (lookups ns) Item g (builtins_key m) in
        chain (on_error drop g read) (fun b => succeed (g,b)) w
    | None =>
        let standard := import_bytes (engine m) (ascii "builtins") None None None 0 in
        chain standard (fun b =>
          chain (on_error drop b (fake_globals b)) (fun g => succeed (g,b))) w
    end.

  (* A dictionary subclass may run a custom __getitem__. Failure is
     replaced by KeyError("__import__") even if it was another error. *)
  Definition dict_hook b : effect W O E := fun w out after =>
    exists result mid, get (lookups ns) Item b (import_key m) w result mid /\
      match result with
      | Returned f => out = Returned f /\ after = mid
      | Raised e => reject (key_error m (import_key m) (Some e)) mid out after
      end.

  Inductive fetch b w : api_result O E -> W -> Prop :=
  | BuiltinsDict out after : dictionary (dictionaries ns) w b ->
      dict_hook b w out after -> fetch b w out after
  | BuiltinsObject out after : ~ dictionary (dictionaries ns) w b ->
      get (lookups ns) Attribute b (import_key m) w out after -> fetch b w out after.

  Definition call f key g fromlist : effect W O E := fun w out after =>
    let kind := route m w f in
    invoke_import m kind f key g g fromlist 0 w out after /\
    match out with Returned _ => kind <> NotCallable | Raised _ => True end.

  Definition refresh key :=
    chain (find reg key) (fun hit =>
      match hit with
      | Some x => succeed x
      | None => reject (key_error m key None)
      end).

  (* Only the side effects of the hook matter. Release its return value
     before consulting the module mapping, with no initialization check. *)
  Definition import_from key g b fromlist :=
    chain (on_error drops [g; b] (fetch b)) (fun f =>
      cleanup drops [g; b; f]
        (chain (call f key g fromlist) (fun x =>
          chain (discard reg x) (fun _ => refresh key)))).

  Definition import_key_object key :=
    chain empty_from (fun fromlist => cleanup drop fromlist
      (chain environment (fun pair => import_from key (fst pair) (snd pair) fromlist))).

  Definition import_module bytes :=
    chain (decode_call (codec_ops ops) UTF8 None bytes)
      (fun key => cleanup drop key (import_key_object key)).

  Definition deprecate :=
    Warnings.warn (warning_ops m) (Some (deprecation_warning m)) deprecated 1.

  Definition no_block bytes :=
    chain deprecate (fun _ => import_module bytes).

  Definition library :=
    chain (get_module reg (importlib_key m)) (fun hit =>
      match hit with
      | Some lib => succeed lib
      | None => import_module (ascii "importlib")
      end).

  Definition reload obj :=
    chain library (fun lib => cleanup drop lib (invoke_reload m lib obj)).

  Definition import_reload key :=
    chain (import_key_object key) (fun x => cleanup drop x (reload x)).

  Lemma refreshed key w obj after :
    refresh key w (Returned obj) after ->
    find reg key w (Returned (Some obj)) after.
  Proof.
    unfold refresh. rewrite chain_returned.
    intros ([x|] & mid & H & Hnext).
    - destruct Hnext as [Heq ->]. by injection Heq as ->.
    - destruct Hnext as (e & Hbad & _). discriminate.
  Qed.

  Lemma imported key w obj after :
    import_key_object key w (Returned obj) after ->
    exists fromlist g b f unused before called released found,
      call f key g fromlist before (Returned unused) called /\
      drop unused None called released /\
      find reg key released (Returned (Some obj)) found /\
      drops [g; b; f; fromlist] None found after.
  Proof.
    unfold import_key_object. rewrite chain_returned.
    intros (fromlist & ready & _ & final & H & Hlist). rewrite chain_returned in H.
    destruct H as ([g b] & start & _ & H). unfold import_from in H. rewrite chain_returned in H.
    destruct H as (f & before & _ & found & H & Hdrop). rewrite chain_returned in H.
    destruct H as (x & called & Hcall & H). rewrite chain_returned in H.
    destruct H as ([] & released & (mid & [_ ->] & Hx) & Hrefresh).
    exists fromlist, g, b, f, x, before, called, released, found.
    split; first done. split; first done. split; first by apply refreshed.
    change (drops ([g; b; f] ++ [fromlist]) None found after).
    apply release_append. exists final. split; first done. by exists after.
  Qed.

  Lemma warning_first bytes w out after :
    (forall x mid, ~ deprecate w (Returned x) mid) ->
    no_block bytes w out after -> exists e, out = Raised e /\ deprecate w (Raised e) after.
  Proof.
    intros Hfail ([x|e] & mid & Hwarn & Hnext); first by exfalso; apply (Hfail x mid).
    destruct Hnext as [-> ->]. by exists e.
  Qed.

  Lemma reload_releases obj w out after :
    reload obj w out after ->
    (exists e, out = Raised e /\ library w (Raised e) after) \/
    (exists lib mid done, library w (Returned lib) mid /\
      invoke_reload m lib obj mid out done /\ drop lib (pending out) done after).
  Proof.
    intros ([lib|e] & mid & H & Hnext).
    - destruct Hnext as (done & Hnext & Hdrop). right. by exists lib, mid, done.
    - destruct Hnext as [-> ->]. left. by exists e.
  Qed.
End Hook.
