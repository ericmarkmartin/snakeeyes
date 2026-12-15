From SnakeEyes.Runtime Require Import Result Effects Traceback.
Require SnakeEyes.Runtime.SourceLine SnakeEyes.Runtime.DictMerge SnakeEyes.Runtime.Collections.

Inductive namespace := Builtins | Globals.
Inductive ownership := Borrow | Strong.
Inductive slot := DirectLocals | LocalsCache.

(* A is an activation identity. A complete interpreter frame can exist
   before there is a corresponding Python object in O. *)
Record scopes (W A O E : Type) := {
  traces : trace_model W O E;
  current : W -> option A;
  info : W -> A -> frame_info O;
  visible : W -> A -> option O;
  materialize : A -> effect W O E;
  clear : E -> W -> W -> Prop;
  builtins : W -> option A -> O;
  globals : W -> A -> O;
  no_frame : W -> E -> W -> Prop;
  (* CO_OPTIMIZED or hidden locals. An explicitly supplied mapping in a
     direct scope can itself be a frame-locals proxy. *)
  indirect : W -> A -> bool;
  make_proxy : O -> effect W O E;
  is_proxy : W -> O -> bool;
  stored : slot -> W -> A -> option O;
  install : slot -> A -> O -> W -> W -> Prop;
  dicts : DictMerge.merge_model W O E;
  release : O -> option E -> W -> W -> Prop
}.
Arguments traces {W A O E} _.
Arguments current {W A O E} _.
Arguments info {W A O E} _.
Arguments visible {W A O E} _.
Arguments materialize {W A O E} _.
Arguments clear {W A O E} _.
Arguments builtins {W A O E} _.
Arguments globals {W A O E} _.
Arguments no_frame {W A O E} _.
Arguments indirect {W A O E} _.
Arguments make_proxy {W A O E} _.
Arguments is_proxy {W A O E} _.
Arguments stored {W A O E} _.
Arguments install {W A O E} _.
Arguments dicts {W A O E} _.
Arguments release {W A O E} _.

Section Scopes.
  Context {W A O E : Type}.
  Variable m : scopes W A O E.

  Definition lookup key w :=
    match key with
    | Builtins => Some (builtins m w (current m w))
    | Globals => option_map (globals m w) (current m w)
    end.

  (* Materialization does not run Python or advance the activation. *)
  Definition expose a : effect W O E := fun w out after =>
    (match visible m w a with
     | Some f => succeed f w out after
     | None => materialize m a w out after
     end) /\
    match out with
    | Returned f => current m after = Some a /\ visible m after a = Some f /\
                     frame_at (traces m) after f = Some (info m w a)
    | Raised _ => True
    end.

  (* Only PyEval_GetFrame clears the allocation error. Resolving a proxy
     for a locals request propagates it. *)
  Definition get_frame w result after :=
    match current m w with
    | None => result = None /\ after = w
    | Some a => SourceLine.quiet (clear m) (expose a) w result after
    end.

  Definition current_code w (f : option O) :=
    match f with
    | Some _ => option_map (fun a => code (info m w a)) (current m w)
    | None => None
    end.

  Lemma get_frame_info w f after :
    get_frame w (Some f) after ->
    exists a, current m w = Some a /\ current m after = Some a /\
              visible m after a = Some f /\
              frame_at (traces m) after f = Some (info m w a).
  Proof.
    unfold get_frame. destruct (current m w) as [a|]; [|intros [H _]; discriminate].
    intros [_ H]. exists a. auto.
  Qed.

  Lemma already_visible w a f result after :
    current m w = Some a -> visible m w a = Some f ->
    get_frame w result after -> result = Some f /\ after = w.
  Proof.
    intros Ha Hf. unfold get_frame. rewrite Ha. destruct result as [o|].
    - intros [Hex _]. rewrite Hf in Hex. destruct Hex as [H ->]. injection H as ->. auto.
    - intros (e & mid & [Hex _] & _). rewrite Hf in Hex. destruct Hex as [H _]. discriminate.
  Qed.

  Definition new_dict := Collections.dict_new_call (DictMerge.store (dicts m)).

  Definition ensure kind a : effect W O E := fun w =>
    match stored m kind w a with
    | Some obj => succeed obj w
    | None => chain new_dict (fun obj mid out after =>
        install m kind a obj mid after /\ stored m kind after a = Some obj /\
        out = Returned obj) w
    end.

  Definition raw_locals a : effect W O E := fun w =>
    if indirect m w a then
      chain (expose a) (fun f mid out after =>
        make_proxy m f mid out after /\
        match out with Returned proxy => is_proxy m after proxy = true | Raised _ => True end) w
    else ensure DirectLocals a w.

  Definition target mode a : effect W O E :=
    match mode with
    | Strong => new_dict
    | Borrow => chain (expose a) (fun _ => ensure LocalsCache a)
    end.

  (* Update overlays entries. A cached key absent from the proxy need
     not disappear. A failure can leave an installed cache half updated. *)
  Definition update mode dst proxy : effect W O E := fun w out after =>
    exists status mid,
      DictMerge.merge (dicts m) dst proxy DictMerge.FromMapping true w status mid /\
      match status with
      | Returned _ => out = Returned dst /\ after = mid
      | Raised e => out = Raised e /\
          match mode with
          | Borrow => after = mid
          | Strong => release m dst (Some e) mid after
          end
      end.

  Definition finish mode a obj : effect W O E := fun w =>
    if is_proxy m w obj then
      cleanup (release m) obj (chain (target mode a) (fun dst => update mode dst obj)) w
    else match mode with
         | Borrow => cleanup (release m) obj (succeed obj) w
         | Strong => succeed obj w
         end.

  Definition get_locals mode : effect W O E := fun w =>
    match current m w with
    | None => reject (no_frame m) w
    | Some a => chain (raw_locals a) (finish mode a) w
    end.

  Lemma locals_without_frame mode w out after :
    current m w = None -> get_locals mode w out after ->
    exists e, out = Raised e /\ no_frame m w e after.
  Proof. intros H. unfold get_locals. rewrite H. auto. Qed.

  Lemma direct_locals mode w a obj out after :
    current m w = Some a -> indirect m w a = false ->
    stored m DirectLocals w a = Some obj -> is_proxy m w obj = false ->
    get_locals mode w out after ->
    out = Returned obj /\
    match mode with Borrow => release m obj None w after | Strong => after = w end.
  Proof.
    intros Ha Hdirect Hobj Hproxy. unfold get_locals. rewrite Ha.
    intros (r & mid & Hraw & Hfinish).
    unfold raw_locals in Hraw. rewrite Hdirect in Hraw. unfold ensure in Hraw.
    rewrite Hobj in Hraw. destruct Hraw as [-> ->]. simpl in Hfinish.
    unfold finish in Hfinish. rewrite Hproxy in Hfinish. destruct mode; [|exact Hfinish].
    destruct Hfinish as (mid & [-> ->] & Hdrop). auto.
  Qed.

  Lemma cache_hit a proxy w dst out after :
    is_proxy m w proxy = true -> stored m LocalsCache w a = Some dst ->
    (exists f, visible m w a = Some f) ->
    finish Borrow a proxy w out after ->
    exists mid, DictMerge.merge (dicts m) dst proxy DictMerge.FromMapping true
      w (match out with Returned _ => Returned tt | Raised e => Raised e end) mid /\
      release m proxy (pending out) mid after /\
      match out with Returned obj => obj = dst | Raised _ => True end.
  Proof.
    intros Hproxy Hdst [f Hf]. unfold finish. rewrite Hproxy.
    intros (mid & (r & ready & Htarget & Hupdate) & Hdrop).
    destruct Htarget as (s & at_frame & [Hex _] & Hensure). rewrite Hf in Hex.
    destruct Hex as [-> ->]. simpl in Hensure. unfold ensure in Hensure. rewrite Hdst in Hensure.
    destruct Hensure as [-> ->]. simpl in Hupdate.
    destruct Hupdate as ([[]|e] & end_update & Hmerge & -> & ->); exists end_update; auto.
  Qed.
End Scopes.
