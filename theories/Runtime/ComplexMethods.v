From Stdlib Require Import ZArith String ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace MapResult
  Methods CheckedMethod Floating ResultCheck.
Require SnakeEyes.Runtime.Metadata.

Definition complex_name := Metadata.ascii "__complex__"%string.
Definition part (imag : bool) := if imag then ImagPart else RealPart.

Record complex_methods (W Id Slot E D : Type) `{Countable Id} := {
  numbers : floating_model W Id E D;
  methods : method_model W Id Slot E;
  exact_complex : W -> Id -> bool;
  warn_complex : Id -> Id -> effect W unit E;
  invalid_complex : Id -> Id -> W -> E -> W -> Prop;
  release_complex : Id -> option E -> W -> W -> Prop
}.
Arguments complex_methods _ _ _ _ _ {_ _}.
Arguments numbers {W Id Slot E D _ _} _.
Arguments methods {W Id Slot E D _ _} _.
Arguments exact_complex {W Id Slot E D _ _} _.
Arguments warn_complex {W Id Slot E D _ _} _.
Arguments invalid_complex {W Id Slot E D _ _} _.
Arguments release_complex {W Id Slot E D _ _} _.

Section Conversion.
  Context `{Countable Id} {W Slot E D : Type}.
  Variable p : complex_methods W Id Slot E D.
  Local Notation fp := (numbers p).
  Local Notation m := (methods p).
  Local Notation payload := (complex_payload fp).
  Local Notation drop := (release_complex p).
  Local Notation pair := (D * D)%type.

  Definition checks := CheckResult payload (exact_complex p) (warn_complex p) (invalid_complex p).
  Definition validate := finish checks drop.
  Definition lookup := find_special (method_attrs m) complex_name.
  Definition method_parts := checked_call m validate.
  Definition real_pair (value : D) := (value,positive_zero fp).
  Definition fallback x := map_effect real_pair (as_double fp x).
  Definition convert := method_or m complex_name validate fallback.

  (* Both accessors read native complex payloads first, even on a
     subclass. For other values, the imaginary accessor must still
     validate the float fallback before it can return positive zero. *)
  Definition parts x : effect W pair E := λ w,
    if present checks w x then read checks x w else convert x w.
  Definition access imag x := map_effect (component imag) (parts x).

  (* Expose precisely the optional probe expected by Runtime.Floating.
     All captured targets and temporary results have been released
     when a successful pair is reported. *)
  Definition probe x : effect W (option pair) E := λ w,
    match lookup w x with
    | Some d => map_effect Some (method_parts d x) w
    | None => succeed None w
    end.
  Definition installed : floating_model W Id E D := {|
    minus_one := minus_one fp; positive_zero := positive_zero fp; bound := bound fp;
    float_payload := float_payload fp; complex_payload := payload;
    integer_payload := integer_payload fp; truncate := truncate fp;
    convert_float := convert_float fp; convert_long := convert_long fp;
    try_complex := probe; construct := construct fp; parse := parse fp;
    get_info := get_info fp; info_fields := info_fields fp
  |}.

  Lemma stored x w z :
    payload w x = Some z -> effect_at (parts x) w (Returned z) w.
  Proof.
    intros Hp out after. rewrite /parts /present /= Hp.
    exact (read_at checks x w z Hp out after).
  Qed.
  Lemma direct imag x w z :
    payload w x = Some z -> effect_at (access imag x) w (Returned (component imag z)) w.
  Proof. intros Hp. exact (map_at _ _ _ _ _ (stored _ _ _ Hp)). Qed.

  Lemma no_payload x w : payload w x = None -> parts x w = convert x w.
  Proof. intros Hp. by rewrite /parts /present /= Hp. Qed.

  Lemma found d x w :
    payload w x = None -> lookup w x = Some d -> parts x w = method_parts d x w.
  Proof. intros Hp Hf. rewrite (no_payload _ _ Hp). exact (selected m _ _ _ _ _ _ Hf). Qed.

  Lemma missing x w :
    payload w x = None -> lookup w x = None -> parts x w = fallback x w.
  Proof. intros Hp Hnone. rewrite (no_payload _ _ Hp). exact (absent m _ _ _ _ _ Hnone). Qed.

  Lemma chosen imag x w out after :
    effect_at (parts x) w out after ->
    effect_at (access imag x) w (map_result (component imag) out) after.
  Proof. apply map_at. Qed.

  Lemma fallback_value imag x w d after :
    payload w x = None -> lookup w x = None -> effect_at (as_double fp x) w (Returned d) after ->
    effect_at (access imag x) w (Returned (if imag then positive_zero fp else d)) after.
  Proof.
    intros Hp Hnone Hraw.
    have Hz : effect_at (parts x) w (Returned (real_pair d)) after.
    { unfold effect_at. rewrite (missing _ _ Hp Hnone). exact (map_at _ _ _ _ _ Hraw). }
    destruct imag; exact (chosen _ _ _ _ _ Hz).
  Qed.

  Lemma fallback_error imag x w e after :
    payload w x = None -> lookup w x = None -> effect_at (as_double fp x) w (Raised e) after ->
    effect_at (access imag x) w (Raised e) after.
  Proof.
    intros Hp Hnone Hraw.
    have Hz : effect_at (parts x) w (Raised e) after.
    { unfold effect_at. rewrite (missing _ _ Hp Hnone). exact (map_at _ _ _ _ _ Hraw). }
    exact (chosen imag _ _ _ _ Hz).
  Qed.
End Conversion.
