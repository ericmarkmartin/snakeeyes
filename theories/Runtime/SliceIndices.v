From Stdlib Require Import ZArith Lia Bool.
From SnakeEyes.Runtime Require Import Result Slices Conversion Integral.
Local Open Scope Z_scope.

Record triple (A : Type) := Triple { start : A; stop : A; step : A }.
Arguments Triple {A} _ _ _.
Arguments start {A} _.
Arguments stop {A} _.
Arguments step {A} _.

Definition complete (indices : triple Z) :=
  Triple (Some (start indices)) (Some (stop indices)) (Some (step indices)).

(* Reverse slices use -1 and length-1 as their boundary sentinels. *)
Definition endpoint len stride n :=
  let shift := if stride <? 0 then -1 else 0 in
  Z.max shift (Z.min (len + shift) (if n <? 0 then len + n else n)).

Definition adjusted len (raw : triple Z) :=
  let clip := endpoint len (step raw) in
  Triple (clip (start raw)) (clip (stop raw)) (step raw).

Definition span distance width :=
  if 0 <? distance then (distance - 1) / width + 1 else 0.
Definition count (indices : triple Z) :=
  let a := start indices in let b := stop indices in let d := step indices in
  if d <? 0 then span (a - b) (-d) else span (b - a) d.
Definition slice_length len raw := count (adjusted len raw).

Lemma endpoint_bounds len stride n :
  0 <= len ->
  let shift := if stride <? 0 then -1 else 0 in
  shift <= endpoint len stride n <= len + shift.
Proof. intros. unfold endpoint. lia. Qed.

Lemma span_member distance width i :
  0 < width -> 0 <= i -> (i < span distance width <-> i * width < distance).
Proof.
  intros Hw Hi. unfold span. destruct (Z.ltb_spec 0 distance).
  - pose proof (Z.div_mod (distance - 1) width ltac:(lia)).
    pose proof (Z.mod_pos_bound (distance - 1) width Hw). nia.
  - nia.
Qed.

Lemma span_bounds len distance width :
  0 <= len -> distance <= len -> 0 < width -> 0 <= span distance width <= len.
Proof.
  intros Hlen Hdistance Hw. split.
  - unfold span. destruct (Z.ltb_spec 0 distance); [|lia].
    pose proof (Z.div_pos (distance - 1) width ltac:(lia) Hw). lia.
  - pose proof (span_member distance width len Hw Hlen). nia.
Qed.

Lemma count_bounds len raw :
  0 <= len -> step raw <> 0 -> 0 <= slice_length len raw <= len.
Proof.
  intros Hlen Hd.
  pose proof (endpoint_bounds len (step raw) (start raw) Hlen) as Ha.
  pose proof (endpoint_bounds len (step raw) (stop raw) Hlen) as Hb.
  unfold slice_length, count, adjusted. simpl in *.
  destruct (Z.ltb_spec (step raw) 0); apply span_bounds; lia.
Qed.

Lemma valid_member len raw i :
  0 <= len -> step raw <> 0 -> 0 <= i < slice_length len raw ->
  0 <= start (adjusted len raw) + i * step raw < len.
Proof.
  intros Hlen Hd [Hi Hcount].
  pose proof (endpoint_bounds len (step raw) (start raw) Hlen) as Ha.
  pose proof (endpoint_bounds len (step raw) (stop raw) Hlen) as Hb.
  unfold slice_length, count, adjusted in *. simpl in *.
  destruct (Z.ltb_spec (step raw) 0); rewrite span_member in Hcount by lia; nia.
Qed.

Definition clamp_step m n := Z.max (-m) (clip_index m n).
Definition default_start m d := if d <? 0 then m else 0.
Definition default_stop m d := if d <? 0 then -(m + 1) else m.
Definition valid_step m d := -m <= d <= m /\ d <> 0.

Lemma clamp_step_fits m n :
  0 < m -> n <> 0 -> valid_step m (clamp_step m n).
Proof. unfold valid_step, clamp_step, clip_index. lia. Qed.

Example reverse_all :
  adjusted 5 (Triple 127 (-128) (-1)) = Triple 4 (-1) (-1) /\
  slice_length 5 (Triple 127 (-128) (-1)) = 5.
Proof. split; reflexivity. Qed.

Example empty_reverse : slice_length 0 (Triple 127 (-128) (-1)) = 0.
Proof. reflexivity. Qed.

Example extreme_step : clamp_step 127 (-128) = -127.
Proof. reflexivity. Qed.


Record indices_model (W O E : Type) := {
  slices : slice_model W O E;
  integers : integral_model W O E;
  none_object : O;
  equal_object : forall x y : O, {x = y} + {x <> y};
  zero_step : W -> E -> W -> Prop;
  (* The legacy API continues after a conversion overflow. Another
     overflow can therefore replace an already pending exception. *)
  overflow : option E -> W -> E -> W -> Prop
}.
Arguments slices {W O E} _.
Arguments integers {W O E} _.
Arguments none_object {W O E} _.
Arguments equal_object {W O E} _.
Arguments zero_step {W O E} _.
Arguments overflow {W O E} _.

Section Indices.
  Context {W O E : Type}.
  Variable model : indices_model W O E.
  Variable m : Z.
  Local Notation fields := (triple (option O)).
  Local Notation writes := (triple (option Z)).
  Local Notation status := (api_result unit E).

  Definition slice_view w x (args : fields) :=
    is_slice (slices model) w x (start args) (stop args) (step args).

  (* PySlice_New treats a NULL argument and an explicit None equally. *)
  Definition explicit obj :=
    match obj with
    | Some x => if equal_object model x (none_object model) then None else Some x
    | None => None
    end.

  Definition read_index value default w out after :=
    match explicit value with
    | None => out = Returned default /\ after = w
    | Some x => extract (integers model) CheckedSigned x w out after
    end.

  (* None in a write set means the old contents of that particular
     output slot survive, including any uninitialized bytes. *)
  Inductive unpack (args : fields) (w : W) : status -> writes -> W -> Prop :=
  | StepFailed e after : read_index (step args) 1 w (Raised e) after ->
      unpack args w (Raised e) (Triple None None None) after
  | StepZero mid e after : read_index (step args) 1 w (Returned 0) mid ->
      zero_step model mid e after ->
      unpack args w (Raised e) (Triple None None (Some 0)) after
  | StartFailed n d mid e after :
      read_index (step args) 1 w (Returned n) mid -> n <> 0 -> d = clamp_step m n ->
      read_index (start args) (default_start m d) mid (Raised e) after ->
      unpack args w (Raised e) (Triple None None (Some d)) after
  | StopFailed n d mid a ready e after :
      read_index (step args) 1 w (Returned n) mid -> n <> 0 -> d = clamp_step m n ->
      read_index (start args) (default_start m d) mid (Returned a) ready ->
      read_index (stop args) (default_stop m d) ready (Raised e) after ->
      unpack args w (Raised e) (Triple (Some (clip_index m a)) None (Some d)) after
  | Unpacked n d mid a ready b after :
      read_index (step args) 1 w (Returned n) mid -> n <> 0 -> d = clamp_step m n ->
      read_index (start args) (default_start m d) mid (Returned a) ready ->
      read_index (stop args) (default_stop m d) ready (Returned b) after ->
      unpack args w (Returned tt)
        (complete (Triple (clip_index m a) (clip_index m b) d)) after.

  Lemma unpack_success args w written after :
    0 < m -> unpack args w (Returned tt) written after ->
    exists raw, written = complete raw /\ valid_step m (step raw).
  Proof.
    intros Hm H. inversion H; subst. eexists. split; [reflexivity|].
    simpl. apply clamp_step_fits; assumption.
  Qed.

  (* This is the ABI function. On failure the macro in the public
     header additionally writes zero to the slice length. *)
  Definition extended args len w out written size after :=
    match out with
    | Raised _ => unpack args w out written after /\ size = None
    | Returned _ => exists raw, unpack args w out (complete raw) after /\
        written = complete (adjusted len raw) /\ size = Some (slice_length len raw)
    end.

  Definition count_call args len w (out : api_result Z E) after :=
    match out with
    | Raised e => exists written, unpack args w (Raised e) written after
    | Returned n => exists raw, unpack args w (Returned tt) (complete raw) after /\
                                 n = slice_length len raw
    end.

  Lemma count_result args len w n after :
    0 < m -> 0 <= len -> count_call args len w (Returned n) after ->
    0 <= n <= len /\ exists written, extended args len w (Returned tt) written (Some n) after.
  Proof.
    intros Hm Hlen [raw [Hunpack ->]].
    destruct (unpack_success _ _ _ _ Hm Hunpack) as [indices [He Hvalid]].
    assert (raw = indices) by (destruct raw, indices; unfold complete in He; simpl in He; congruence).
    subst indices. split.
    - apply count_bounds; [assumption|exact (proj2 Hvalid)].
    - exists (complete (adjusted len raw)), raw. auto.
  Qed.

  Definition offset len n := if n <? 0 then n + len else n.

  (* GetIndices demands an actual integer. Non-integers stop it
     immediately without calling __index__ or setting an error. *)
  Definition legacy_read value (default : Z) adjust w pending result next after :=
    match explicit value with
    | None => result = Some default /\ next = pending /\ after = w
    | Some x =>
        match integer_payload (integers model) w x with
        | None => result = None /\ next = pending /\ after = w
        | Some n =>
            if (-(m+1) <=? n) && (n <=? m)
            then result = Some (adjust n) /\ next = pending /\ after = w
            else result = Some (adjust (-1)) /\
                 exists e, next = Some e /\ overflow model pending w e after
        end
    end.

  Definition accepts len a b d := (b <=? len) && (a <? len) && negb (d =? 0).

  Definition legacy (args : fields) len w ok (written : writes) next after :=
    exists first err,
      legacy_read (step args) 1 (fun n => n) w None (step written) err first /\
      match step written with
      | None => ok = false /\ start written = None /\ stop written = None /\
                next = err /\ after = first
      | Some d =>
          exists second err',
            legacy_read (start args) (if d <? 0 then len - 1 else 0)
              (offset len) first err (start written) err' second /\
            match start written with
            | None => ok = false /\ stop written = None /\ next = err' /\ after = second
            | Some a =>
                legacy_read (stop args) (if d <? 0 then -1 else len)
                  (offset len) second err' (stop written) next after /\
                ok = match stop written with
                     | None => false
                     | Some b => accepts len a b d
                     end
            end
      end.

  Lemma legacy_complete args len w written next after :
    legacy args len w true written next after ->
    exists a b d, written = complete (Triple a b d) /\ b <= len /\ a < len /\ d <> 0.
  Proof.
    destruct written as [[a|] [b|] [d|]]; intros [first [err [_ H]]]; simpl in H;
      try (destruct H as [H _]; discriminate);
      destruct H as [second [err' [_ H]]]; try (destruct H as [H _]; discriminate);
      destruct H as [_ H]; try discriminate.
    exists a, b, d. split; [reflexivity|]. unfold accepts in H.
    symmetry in H. rewrite !Bool.andb_true_iff, Bool.negb_true_iff, Z.eqb_neq,
      Z.leb_le, Z.ltb_lt in H. tauto.
  Qed.
End Indices.
