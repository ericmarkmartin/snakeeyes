From Stdlib Require Import List Bool ZArith Lia ssreflect.
From SnakeEyes.Runtime Require Import Result Effects OnError BufferLayout BufferOrder BufferAccess.
Import ListNotations.
Local Open Scope Z_scope.

Inductive mode := Read | Write.
Definition mode_number m := match m with Read => 256 | Write => 512 end.
Definition read_only m := match m with Read => true | Write => false end.

Definition raw_bytes {B} (base : B) n how := byte_buffer base n (read_only how) 284.

(* Memoryviews reconstruct missing shape and stride arrays. A raw
   one-dimensional descriptor without shape keeps the original item size. *)
Definition complete_geometry (g : geometry) :=
  match shape g with
  | Some _ => expanded g
  | None =>
      if Nat.eqb (dimensions g) 0 then g
      else Geometry (byte_count g) (item_bytes g) 1
        (Some [byte_count g / item_bytes g]) (Some [item_bytes g]) None
  end.

Definition complete {B} (b : buffer B) :=
  Buffer (base_id b) (complete_geometry (layout b)) (readonly b)
    (match format_bytes b with Some fmt => Some fmt | None => Some [66] end).

Definition raw_descriptor {B} (b : buffer B) :=
  valid_geometry (layout b) /\
  (shape (layout b) = None -> byte_count (layout b) mod item_bytes (layout b) = 0).

Lemma raw_complete {B} (base : B) n how :
  complete (raw_bytes base n how) = raw_bytes base n how.
Proof. reflexivity. Qed.

Lemma shape_reconstructed g :
  shape g = None -> dimensions g = 1%nat ->
  shape (complete_geometry g) = Some [byte_count g / item_bytes g] /\
  strides (complete_geometry g) = Some [item_bytes g].
Proof. intros Hshape Hrank. unfold complete_geometry. by rewrite Hshape Hrank. Qed.

Inductive source (T O B : Type) :=
| External (b : buffer B)
| Export (i : issued T O B)
| PrivateBytes (obj : O).
Arguments External {T O B} _.
Arguments Export {T O B} _.
Arguments PrivateBytes {T O B} _.

Inductive view_state (G B : Type) :=
| OpenView (group : G) (descriptor : buffer B)
| ReleasedView
| RestrictedView.
Arguments OpenView {G B} _ _.
Arguments ReleasedView {G B}.
Arguments RestrictedView {G B}.

Inductive view_error := BadBase | TooManyDimensions | Released | Restricted |
                         ExpectedBuffer | NotWritable | NotContiguous.

Record view_model (W O B K T E G : Type) := ViewModel {
  buffers : access_model W O B K T E;
  view_at : W -> O -> option (view_state G B);
  backing : W -> G -> option (source T O B);
  fail_view : view_error -> W -> E -> W -> Prop;
  new_group : effect W G E;
  forget_group : G -> option E -> W -> W -> Prop;
  attach : G -> buffer B -> effect W O E;
  copy_view : O -> Z -> effect W O E;
  same_items : W -> O -> W -> O -> Prop;
  drop_object : O -> option E -> W -> W -> Prop
}.
Arguments buffers {W O B K T E G} _.
Arguments view_at {W O B K T E G} _.
Arguments backing {W O B K T E G} _.
Arguments fail_view {W O B K T E G} _.
Arguments new_group {W O B K T E G} _.
Arguments forget_group {W O B K T E G} _.
Arguments attach {W O B K T E G} _.
Arguments copy_view {W O B K T E G} _.
Arguments same_items {W O B K T E G} _.
Arguments drop_object {W O B K T E G} _.

Definition copy_layout {B} (b : buffer B) order (base : B) :=
  let g := layout b in
  Buffer base (packed (copy_order order g) (item_bytes g) (option_list (shape g)))
         true (format_bytes b).

Section Views.
  Context {W O B K T E G : Type}.
  Variable m : view_model W O B K T E G.
  Local Notation fail := (fail_view m).
  Local Notation api := (buffers m).
  Local Notation discard := (forget_group m).
  Local Notation drop := (drop_object m).
  Implicit Types (b : buffer B).

  (* A successful result is a new view. Its descriptor is distinct
     from the master, and may describe a slice of a larger export. *)
  Definition publish group origin b : effect W O E :=
    fun w out after =>
      (if Nat.ltb 64 (dimensions (layout b)) then reject (fail TooManyDimensions)
       else attach m group b) w out after /\
      match out with
      | Returned y => view_at m after y = Some (OpenView group (complete b)) /\
                       backing m after group = Some origin /\ view_at m w y = None
      | Raised _ => True
      end.

  Definition from_buffer (arg : option (buffer B)) : effect W O E :=
    match arg with
    | None => reject (fail BadBase)
    | Some b =>
        chain (new_group m) (fun g =>
          on_error discard g (publish g (External b) b))
    end.

  Definition from_memory base n how := from_buffer (Some (raw_bytes base n how)).

  Definition from_exporter x : effect W O E :=
    chain (new_group m) (fun group =>
      on_error discard group
        (chain (acquire api x 284) (fun i =>
          on_error (release api) i (publish group (Export i) (contents i))))).

  Definition from_object x : effect W O E :=
    fun w =>
      match view_at m w x with
      | Some ReleasedView => reject (fail Released) w
      | Some RestrictedView => reject (fail Restricted) w
      | Some (OpenView group b) => fun out after =>
          exists origin, backing m w group = Some origin /\ publish group origin b w out after
      | None =>
          match get_slot api w x with
          | Some _ => from_exporter x w
          | None => reject (fail ExpectedBuffer) w
          end
      end.

  Definition via_shared x : effect W O E :=
    chain (from_object x) (fun first => cleanup drop first (from_object first)).

  Definition packed_copy x b order : effect W O E :=
    fun w out after => copy_view m x order w out after /\
      match out with
      | Returned y => exists group storage owner,
          view_at m after y = Some (OpenView group (copy_layout b order storage)) /\
          backing m after group = Some (PrivateBytes owner) /\ same_items m w x after y
      | Raised _ => True
      end.

  (* Read access can reuse an already writable view. Only a copied
     result is forced read-only. The temporary is kept on direct return. *)
  Definition choose_view how order x b : effect W O E :=
    if match how with Write => readonly b | Read => false end then
      cleanup drop x (reject (fail NotWritable))
    else if contiguous order (layout b) then succeed x
    else cleanup drop x
      (match how with
       | Write => reject (fail NotContiguous)
       | Read => packed_copy x b order
       end).

  Definition get_contiguous x how order : effect W O E :=
    chain (from_object x) (fun temp w out after =>
      exists group b, view_at m w temp = Some (OpenView group b) /\
        choose_view how order temp b w out after).

  Lemma external_origin b w y after :
    from_buffer (Some b) w (Returned y) after ->
    exists g, view_at m after y = Some (OpenView g (complete b)) /\
              backing m after g = Some (External b).
  Proof.
    intros H. apply chain_returned in H. destruct H as (g & mid & _ & _ & Hv & Hb & _).
    by exists g.
  Qed.

  Lemma object_view x w y after :
    from_object x w (Returned y) after ->
    exists g b, view_at m after y = Some (OpenView g b).
  Proof.
    unfold from_object. destruct (view_at m w x) as [[g b| |]|].
    - intros (origin & _ & _ & Hv & _). by exists g,(complete b).
    - intros [? [He _]]. discriminate.
    - intros [? [He _]]. discriminate.
    - destruct (get_slot api w x); last (intros [? [He _]]; discriminate).
      intros H. apply chain_returned in H. destruct H as (g & mid & _ & H).
      apply keep_success in H. apply chain_returned in H.
      destruct H as (i & t & _ & _ & Hv & _). by exists g,(complete (contents i)).
  Qed.

  Lemma inherited_group x w g b y after :
    view_at m w x = Some (OpenView g b) ->
    from_object x w (Returned y) after ->
    y <> x /\ view_at m after y = Some (OpenView g (complete b)) /\
    exists origin, backing m w g = Some origin /\ backing m after g = Some origin.
  Proof.
    intros Hview. unfold from_object. rewrite Hview.
    intros (origin & Hbefore & _ & Hv & Hafter & Hfresh).
    split; [congruence|]. split; first done. by exists origin.
  Qed.

  Lemma share_success x w y after :
    via_shared x w (Returned y) after ->
    exists first mid g b ready,
      from_object x w (Returned first) mid /\ view_at m mid first = Some (OpenView g b) /\
      first <> y /\ view_at m ready y = Some (OpenView g (complete b)) /\
      drop first None ready after.
  Proof.
    unfold via_shared. rewrite chain_returned.
    intros (first & mid & Hget & ready & Hnew & Hdrop).
    destruct (object_view _ _ _ _ Hget) as (g & b & Hv).
    destruct (inherited_group _ _ _ _ _ _ Hv Hnew) as (Hne & Hview & _).
    exists first,mid,g,b,ready. auto.
  Qed.

  Lemma writable_alias x order w y after :
    get_contiguous x Write order w (Returned y) after ->
    from_object x w (Returned y) after /\
    exists group b, view_at m after y = Some (OpenView group b) /\
      readonly b = false /\ contiguous order (layout b) = true.
  Proof.
    unfold get_contiguous. rewrite chain_returned.
    intros (temp & mid & Hget & g & b & Hv & Hchoose).
    unfold choose_view in Hchoose. destruct (readonly b) eqn:Hro.
    - destruct Hchoose as [? [[? [He _]] _]]. discriminate.
    - destruct (contiguous order (layout b)) eqn:Hc.
      + destruct Hchoose as [[= ->] ->]. split; first done. by exists g,b.
      + destruct Hchoose as [? [[? [He _]] _]]. discriminate.
  Qed.
End Views.
