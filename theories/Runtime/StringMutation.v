From Stdlib Require Import List ZArith Bool Lia.
From SnakeEyes.Runtime Require Import Result Indexed Text Codecs.
Import ListNotations.
Local Open Scope Z_scope.

Inductive family := Unicode | ByteSequence.
Inductive ownership := Keep | Consume.
Inductive storage := Characters | MutableBytes.
Inductive problem := BadAppend | AppendOverflow | NegativeLength | ActiveExport
                   | NotCompact | InvalidIndex | NotWritable | TooWide.

(* A resize can leave positions that have never been initialized. In
   particular they cannot be interpreted as Python NUL characters. *)
Definition cells := list (option Z).
Definition resized (old : cells) n :=
  firstn (Z.to_nat n) old ++ repeat None (Z.to_nat n - length old).

Lemma resized_length old n :
  0 <= n -> Z.of_nat (length (resized old n)) = n.
Proof.
  intros H. unfold resized. rewrite length_app, length_firstn, repeat_length. lia.
Qed.

Lemma grow_one s c :
  replace_at (resized (map (@Some Z) s) (character_count s + 1))
    (character_count s) (Some c) = map Some (s ++ [c]).
Proof.
  unfold replace_at, resized, character_count.
  replace (Z.to_nat (Z.of_nat (length s) + 1)) with (S (length s)) by lia.
  assert (Hfirst : firstn (S (length s)) (map Some s) = map Some s) by
    (apply firstn_all2; rewrite length_map; lia).
  rewrite Nat2Z.id, Hfirst.
  rewrite length_map, Nat.sub_succ_l by lia. rewrite Nat.sub_diag.
  rewrite firstn_app, firstn_all2 by (rewrite length_map; lia).
  rewrite length_map, Nat.sub_diag, firstn_O, app_nil_r.
  rewrite skipn_all2 by (rewrite length_app, length_map; simpl; lia).
  rewrite map_app. reflexivity.
Qed.

Record mutation_model (W O E : Type) := {
  codecs : codec_model W O E;
  empty : O;
  exact_bytes : W -> O -> bool;
  (* The text operation consumes the left reference even on failure.
     The buffer operation does so only for Bytes.
     Snapshots for arbitrary exporters are taken at the point of copy,
     after any changes made by acquiring the other operand. *)
  append_text : O -> O -> W -> api_result O E -> W -> Prop;
  copy_buffers : buffer_kind -> O -> O -> W -> api_result (text * text * O) E -> W -> Prop;
  release : O -> option E -> W -> W -> Prop;
  fail : problem -> W -> E -> W -> Prop;

  interned : W -> text -> option O;
  intern_effect : O -> W -> O -> W -> Prop;
  contents : storage -> W -> O -> option cells;
  (* None for noncompact strings. The maximum is a property of the
     representation, not the largest character currently stored. *)
  limit : W -> O -> option Z;
  writable : W -> O -> bool;
  exported : W -> O -> bool;
  write_effect : O -> Z -> Z -> W -> W -> Prop;
  resize_effect : storage -> O -> Z -> W -> api_result O E -> W -> Prop
}.
Arguments codecs {W O E} _.
Arguments empty {W O E} _.
Arguments exact_bytes {W O E} _.
Arguments append_text {W O E} _.
Arguments copy_buffers {W O E} _.
Arguments release {W O E} _.
Arguments fail {W O E} _.
Arguments interned {W O E} _.
Arguments intern_effect {W O E} _.
Arguments contents {W O E} _.
Arguments limit {W O E} _.
Arguments writable {W O E} _.
Arguments exported {W O E} _.
Arguments write_effect {W O E} _.
Arguments resize_effect {W O E} _.

Section Append.
  Context {W O E : Type}.
  Variable model : mutation_model W O E.
  Variable bound : Z.
  Let cm := codecs model.
  Let tm := strings cm.

  Definition snapshot w x s := exact_bytes model w x = true -> buffer cm Bytes w x = Some s.

  Definition concat kind x y w out after :=
    match out with
    | Raised e => copy_buffers model kind x y w (Raised e) after
    | Returned result => exists a b,
        copy_buffers model kind x y w (Returned (a,b,result)) after /\
        snapshot w x a /\ snapshot w y b /\ character_count (a ++ b) <= bound /\
        buffer cm kind after result = Some (a ++ b)
    end.

  Lemma concat_bytes kind x y w a b result after :
    exact_bytes model w x = true -> buffer cm Bytes w x = Some a ->
    exact_bytes model w y = true -> buffer cm Bytes w y = Some b ->
    concat kind x y w (Returned result) after ->
    buffer cm kind after result = Some (a ++ b).
  Proof.
    intros Hx Ha Hy Hb [u [v [_ [Hu [Hv [_ H]]]]]].
    specialize (Hu Hx). specialize (Hv Hy). congruence.
  Qed.

  Definition drop obj err w after :=
    match obj with Some x => release model x err w after | None => after = w end.

  Definition clear why left (err : option E) w (result : option O) next after :=
    result = None /\ exists e mid,
      next = Some e /\
      (match err with
       | Some previous => e = previous /\ mid = w
       | None => fail model why w e mid
       end) /\ drop left (Some e) mid after.

  Definition append_unicode x y a b w result next after :=
    if bound <? character_count (a ++ b) then
      clear AppendOverflow (Some x) None w result next after
    else exists out, append_text model x y w out after /\
      (result,next) = encode_result (@Some O) None out /\
      (x = empty model -> out = Returned y) /\
      (y = empty model -> out = Returned x) /\
      match out with
      | Returned z => string_view tm after z (a ++ b)
      | Raised _ => True
      end.

  Definition append_core kind left right w err result next after :=
    match kind, left, right with
    | ByteSequence, None, _ => result = None /\ next = err /\ after = w
    | ByteSequence, Some x, None => result = None /\ next = err /\ release model x err w after
    | ByteSequence, Some x, Some y => exists out, concat Bytes x y w out after /\
        (result,next) = encode_result (@Some O) None out
    | Unicode, Some x, Some y =>
        match payload tm w x, payload tm w y with
        | Some a, Some b => append_unicode x y a b w result next after
        | _, _ => clear BadAppend left err w result next after
        end
    | Unicode, _, _ => clear BadAppend left err w result next after
    end.

  Definition stable_result kind result mid after :=
    match result with
    | None => True
    | Some obj =>
        match kind with
        | Unicode => forall s, string_view tm mid obj s -> string_view tm after obj s
        | ByteSequence => buffer cm Bytes after obj = buffer cm Bytes mid obj
        end
    end.

  (* AndDel always drops its second reference, even if the first
     operation failed or was skipped because the destination was NULL. *)
  Definition append kind mode left right w err result next after :=
    exists mid, append_core kind left right w err result next mid /\
      match mode with
      | Keep => after = mid
      | Consume => drop right next mid after /\ stable_result kind result mid after
      end.

  Lemma concat_null right w err result next after :
    append ByteSequence Consume None right w err result next after ->
    result = None /\ next = err /\ drop right err w after.
  Proof. intros [mid [[-> [-> ->]] [H _]]]. auto. Qed.

  Lemma appended_text mode x y w a b z next after :
    payload tm w x = Some a -> payload tm w y = Some b ->
    append Unicode mode (Some x) (Some y) w None (Some z) next after ->
    next = None /\ string_view tm after z (a ++ b).
  Proof.
    intros Hx Hy [mid [H Hdrop]]. unfold append_core in H. rewrite Hx, Hy in H.
    unfold append_unicode in H.
    destruct (bound <? _); [destruct H as [H _]; discriminate|].
    destruct H as [[obj|e] [_ [Heq [_ [_ H]]]]]; [injection Heq as -> ->|discriminate].
    split; [reflexivity|]. destruct mode; simpl in Hdrop; [subst|destruct Hdrop as [_ Hdrop]]; auto.
  Qed.

  Lemma append_failed mode x y w next after :
    append Unicode mode (Some x) (Some y) w None None next after ->
    exists err, next = Some err.
  Proof.
    intros [mid [H _]]. unfold append_core in H.
    destruct (payload tm w x), (payload tm w y);
      try (destruct H as [_ [e [_ [-> _]]]]; eauto).
    unfold append_unicode in H. destruct (bound <? _).
    - destruct H as [_ [e [_ [-> _]]]]. eauto.
    - destruct H as [[z|e] [_ [Heq _]]]; [discriminate|]. injection Heq as ->. eauto.
  Qed.

  Definition intern x s w obj after :=
    string_view tm after obj s /\
      if exact_string tm w x then
        intern_effect model x w obj after /\
        match interned model w s with
        | Some existing => obj = existing /\ interned model after s = Some obj
        | None => obj = x /\ (interned model after s = Some obj \/ interned model after s = None)
        end
      else obj = x /\ after = w.
End Append.


Section Storage.
  Context {W O E : Type}.
  Variable model : mutation_model W O E.
  Let cm := codecs model.

  Definition storage_view kind w x data :=
    contents model kind w x = Some data /\
    forall s, data = map Some s ->
      match kind with
      | Characters => string_view (strings cm) w x s
      | MutableBytes => buffer cm ByteArray w x = Some s
      end.

  Definition resize_allowed kind (n : Z) :=
    match kind with Characters => True | MutableBytes => 0 <= n end.

  Definition retained why w (out : api_result unit E) after :=
    exists e, out = Raised e /\ fail model why w e after.

  Definition locked kind w x :=
    match kind with Characters => false | MutableBytes => exported model w x end.

  (* The unchanged-length fast path precedes the export check. A successful
     bytearray resize always keeps the object even when its data moves. *)
  Definition resize_step kind x (old : cells) n w y out after :=
    if n <? 0 then y = x /\ retained NegativeLength w out after
    else if n =? Z.of_nat (length old) then y = x /\ out = Returned tt /\ after = w
    else if locked kind w x then y = x /\ retained ActiveExport w out after
    else
      resize_effect model kind x n w
        (match out with Returned _ => Returned y | Raised e => Raised e end) after /\
      (kind = MutableBytes -> y = x) /\
      (kind = Characters -> n = 0 -> y = empty model /\ out = Returned tt).

  Definition resize kind x old n w y data out after :=
    resize_step kind x old n w y out after /\
    (match out with
     | Returned _ => data = resized old n
     | Raised _ => y = x /\ data = old
     end) /\ storage_view kind after y data.

  Lemma unchanged_size kind x old w y data out after :
    resize kind x old (Z.of_nat (length old)) w y data out after ->
    y = x /\ data = old /\ out = Returned tt /\ after = w.
  Proof.
    intros [H [Hd _]]. unfold resize_step in H.
    assert (Hge : (Z.of_nat (length old) <? 0) = false) by (apply Z.ltb_ge; lia).
    rewrite Hge in H. rewrite Z.eqb_refl in H.
    destruct H as [-> [-> ->]]. simpl in Hd. subst.
    unfold resized. rewrite Nat2Z.id, firstn_all, Nat.sub_diag, app_nil_r. auto.
  Qed.

  Lemma exported_resize x old n w y data out after :
    0 <= n -> n <> Z.of_nat (length old) -> exported model w x = true ->
    resize MutableBytes x old n w y data out after ->
    y = x /\ data = old /\ retained ActiveExport w out after.
  Proof.
    intros Hn Hchanged Hexport [H [Hd _]]. unfold resize_step, locked in H.
    apply Z.ltb_ge in Hn. rewrite Hn in H. apply Z.eqb_neq in Hchanged. rewrite Hchanged, Hexport in H.
    destruct H as [-> [err [-> H]]]. simpl in Hd.
    split; [reflexivity|]. split; [exact (proj2 Hd)|]. exists err. auto.
  Qed.

  Definition write_error w x (data : cells) index ch :=
    match limit model w x with
    | None => Some NotCompact
    | Some high =>
        match at_index data index with
        | None => Some InvalidIndex
        | Some _ => if writable model w x then
                      if high <? ch then Some TooWide else None
                    else Some NotWritable
        end
    end.

  Definition write x old index ch w data out after :=
    storage_view Characters after x data /\
    match write_error w x old index ch with
    | None => out = Returned tt /\ write_effect model x index ch w after /\
              data = replace_at old index (Some ch)
    | Some why => retained why w out after /\ data = old
    end.

  Lemma written x old i ch w data after :
    write x old i ch w data (Returned tt) after ->
    data = replace_at old i (Some ch) /\ at_index data i = Some (Some ch).
  Proof.
    intros [_ H]. unfold write_error in H. destruct (limit model w x);
      [|destruct H as [[e [He _]] _]; discriminate].
    destruct (at_index old i) eqn:Hi; [|destruct H as [[e [He _]] _]; discriminate].
    destruct (writable model w x); [|destruct H as [[e [He _]] _]; discriminate].
    destruct (_ <? _); [destruct H as [[e [He _]] _]; discriminate|].
    destruct H as [_ [_ ->]]. split; [reflexivity|eapply replacement_visible; eassumption].
  Qed.

  Lemma finish_growth x s w y extended mid ch data after :
    resize Characters x (map Some s) (character_count s + 1) w y extended (Returned tt) mid ->
    write y extended (character_count s) ch mid data (Returned tt) after ->
    data = map Some (s ++ [ch]) /\ string_view (strings cm) after y (s ++ [ch]).
  Proof.
    intros [_ [-> _]] Hwrite.
    destruct (written _ _ _ _ _ _ _ Hwrite) as [Hdata _]. rewrite grow_one in Hdata.
    destruct Hwrite as [[_ H] _]. auto.
  Qed.
End Storage.
