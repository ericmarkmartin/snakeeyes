From Stdlib Require Import ssreflect.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Dictionary Lookup
  FilteredLookup ProxyLookup RequiredItem.

(* A deterministic instance of item dispatch. Each callback can update
   the world. The exception constructor may itself raise another error. *)
Record lookup_program (W O E : Type) := LookupProgram {
  target : W -> O -> option O;
  exact : W -> O -> bool;
  probe : O * O -> W -> api_result (option O) E * W;
  fault : O * O -> W -> E * W;
  slot : lookup_kind -> O * O -> W -> api_result O E * W;
  matches : lookup_kind -> E -> bool;
  clear : E -> W -> W;
  release : O -> W -> W;
  notify : E -> W -> W
}.
Arguments LookupProgram {W O E}.
Arguments target {W O E} _.
Arguments exact {W O E} _.
Arguments probe {W O E} _.
Arguments fault {W O E} _.
Arguments slot {W O E} _.
Arguments matches {W O E} _.
Arguments clear {W O E} _.
Arguments release {W O E} _.
Arguments notify {W O E} _.

Section Program.
  Context {W O E : Type}.
  Variable p : lookup_program W O E.

  Definition tables : dict_model W O E := {|
    dictionary w x := exact p w x = true;
    lookup_value x k w out after :=
      out = (probe p (x,k) w).1 /\ after = (probe p (x,k) w).2;
    suppress_error e w after := after = clear p e w
  |}.

  Definition miss x k w e after :=
    e = (fault p (x,k) w).1 /\ after = (fault p (x,k) w).2.

  Definition other : lookup_model W O E := {|
    get kind x k w out after :=
      out = (slot p kind (x,k) w).1 /\ after = (slot p kind (x,k) w).2;
    direct_lookup _ _ _ := None;
    is_missing := matches p;
    clear_missing e w after := after = clear p e w;
    discard_value v w after := after = release p v w;
    report e w after := after = notify p e w
  |}.

  Definition inner := items tables miss (exact p) other.
  Definition model := forwarded (target p) inner.

  Definition absent (a : O * O) w : api_result O E * W :=
    (Raised (fault p a w).1,(fault p a w).2).

  Definition require x k w :=
    match probe p (x,k) w with
    | (Returned (Some value), after) => (Returned value, after)
    | (Returned None, mid) => absent (x,k) mid
    | (Raised e, after) => (Raised e, after)
    end.

  Definition read x k w :=
    let y := source (target p) w x in
    if exact p w y then require y k w else slot p Item (y,k) w.

  Definition optional x k w :=
    match direct_lookup model Item w x with
    | Some _ => probe p (x,k) w
    | None => match read x k w with
      | (Returned value, after) => (Returned (Some value), after)
      | (Raised e, mid) => if matches p Item e then (Returned None, clear p e mid)
                           else (Raised e, mid)
      end
    end.

  Definition finish policy (raw : api_result (option O) E * W) : api_result bool E * W :=
    match raw with
    | (Returned (Some v), mid) => (Returned true, release p v mid)
    | (Returned None, mid) => (Returned false, mid)
    | (Raised e, mid) => match policy with
        | Propagate => (Raised e, mid)
        | ReportUnraisable => (Returned false, notify p e mid)
        end
    end.
  Definition check policy x k w := finish policy (optional x k w).

  Lemma probe_at x k w :
    let answer := probe p (x,k) w in
    effect_at (lookup_value tables x k) w answer.1 answer.2.
  Proof. by intros answer r after. Qed.

  Lemma require_at x k w :
    effect_at (required tables miss x k) w (require x k w).1 (require x k w).2.
  Proof.
    have H := probe_at x k w. rewrite /require.
    destruct (probe p (x,k) w) as [[[v|]|e] mid].
    - by apply required_hit.
    - eapply required_absent; first exact H. by intros.
    - by apply required_error.
  Qed.

  Lemma read_at x k w :
    effect_at (get model Item x k) w (read x k w).1 (read x k w).2.
  Proof.
    intros r after. rewrite /read /model /=.
    destruct (exact p w (source (target p) w x)); last done.
    apply require_at.
  Qed.

  Lemma optional_at x k w :
    effect_at (optional_lookup model Item x k) w (optional x k w).1 (optional x k w).2.
  Proof.
    rewrite /optional. destruct (direct_lookup model Item w x) as [action|] eqn:Hd.
    - intros r after. rewrite /optional_lookup Hd. simpl in Hd.
      destruct (target p w x); first discriminate.
      destruct (exact p w x); last discriminate.
      injection Hd as <-. done.
    - have Hread := read_at x k w. destruct (read x k w) as [[v|e] mid].
      + by apply optional_slot_found.
      + destruct (matches p Item e) eqn:Hmatch.
        * eapply optional_slot_missing; [exact Hd|exact Hread|exact Hmatch|by intros].
        * by apply optional_slot_error.
  Qed.

  Lemma finish_at policy raw mid :
    let answer := finish policy (raw,mid) in
    effect_at (finish_presence model policy raw) mid answer.1 answer.2.
  Proof. by destruct policy, raw as [[v|]|e]; intros. Qed.

  Lemma check_at policy x k w :
    let answer := check policy x k w in
    effect_at (λ before, presence model Item x k before policy) w answer.1 answer.2.
  Proof.
    intros answer r after. rewrite /presence.
    rewrite (check_optional_at model _ policy _ _ _ _ _ (optional_at x k w)).
    rewrite /answer /check. destruct (optional x k w). apply finish_at.
  Qed.
End Program.
