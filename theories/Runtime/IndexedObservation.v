From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Conversion Integral
  IndexedInteger IndexedResult BaseLiteral BaseRoundTrip IndexedPool.
Local Open Scope Z_scope.

Definition forged : text := [48;120;102;102;0;121].
Definition spelling_id b :=
  match b with 2 => binary | 8 => octal | 16 => hexadecimal | _ => decimal end.
Definition spelling cfg (_ : history) x :=
  if Nat.eqb x source then Some forged else
  if Nat.eqb x binary then Some (literal 2 (number cfg)) else
  if Nat.eqb x octal then Some (literal 8 (number cfg)) else
  if Nat.eqb x hexadecimal then Some (literal 16 (number cfg)) else
  if Nat.eqb x decimal then Some (literal 10 (number cfg)) else None.

Lemma spelling_id_value cfg w b :
  valid_base b -> spelling cfg w (spelling_id b) = Some (literal b (number cfg)).
Proof. by intros [-> | [-> | [-> | ->]]]. Qed.

Definition cutoff := 2 ^ (1000 * 30).
Definition delegated b n := (b =? 10) && (cutoff <=? Z.abs n).
Definition rendered cfg w b : api_result nat nat :=
  if delegated b (number cfg) then
    match selected cfg w with
    | Standard => Returned (spelling_id b)
    | AliasSource => Returned source
    | Reject => Raised formatter_id
    end
  else Returned (spelling_id b).

Definition service cfg : formatter history nat nat :=
  Formatter (spelling cfg) (cpython_threshold 30)
    (λ w _ _, selected cfg w = Standard)
    (λ tmp b n w out after, n = number cfg /\ out = rendered cfg w b /\
      after = w ++ [Render tmp b])
    (λ b w e after, e = radix_id /\ after = w ++ [Invalid b]).

Lemma native_iff cfg b n :
  native_digits (service cfg) b n <-> delegated b n = false.
Proof.
  change (b <> 10 \/ Z.abs n < cutoff <-> delegated b n = false).
  by rewrite /delegated Bool.andb_false_iff Z.eqb_neq Z.leb_gt.
Qed.

Lemma delegated_result cfg tmp w b :
  valid_base b ->
  match rendered cfg w b with
  | Returned y => exists s, spelling cfg (w ++ [Render tmp b]) y = Some s /\
      (canonical_at (service cfg) w tmp b (number cfg) -> s = literal b (number cfg))
  | Raised _ => True
  end.
Proof.
  intros Hb. unfold rendered. destruct (delegated b (number cfg)) eqn:Hd; last first.
  { exists (literal b (number cfg)). split; last done. by apply spelling_id_value. }
  destruct (selected cfg w) eqn:Hs; last done.
  - exists (literal b (number cfg)). split; last done. by apply spelling_id_value.
  - exists forged. split; first done.
    intros [Hnative|Htrust].
    + apply native_iff in Hnative. congruence.
    + change (selected cfg w = Standard) in Htrust. congruence.
Qed.

Lemma render_exact cfg tmp w b :
  valid_base b ->
  effect_at (format (service cfg) tmp b (number cfg)) w
    (rendered cfg w b) (w ++ [Render tmp b]).
Proof.
  intros Hb out after. split.
  - intros [[_ H] _]. exact H.
  - intros [-> ->]. split; first done. exact (delegated_result cfg tmp w b Hb).
Qed.

Lemma keeps_text cfg : preserves_text (profile cfg) (service cfg).
Proof. intros tmp b n mid value ready after s Hrender Hs Hd. exact Hs. Qed.

Definition index_output cfg :=
  if promote cfg then Raised warning_id else copy_result cfg.
Definition copied cfg := validated ++ [Copy; Drop temporary (pending (copy_result cfg))].
Definition index_trace cfg := if promote cfg then stopped else copied cfg.

Theorem index_exact cfg :
  effect_at (public_index (profile cfg) source) [] (index_output cfg) (index_trace cfg).
Proof.
  unfold index_output, index_trace. destruct (promote cfg) eqn:Hp.
  - by apply chain_error_at, promoted.
  - eapply subclass_answer; first exact (acquisition _ Hp).
    + change (temporary <> integer). discriminate.
    + apply copy_exact.
    + by intros last.
Qed.

Theorem direct_exact cfg w :
  effect_at (public_index (profile cfg) integer) w (Returned integer) w.
Proof.
  apply (exact_answer _ _ _ (number cfg)); last done.
  by intros out after.
Qed.

Definition base_output cfg b : api_result nat nat :=
  if bool_decide (valid_base b) then
    if promote cfg then Raised warning_id else rendered cfg validated b
  else Raised radix_id.
Definition formatted cfg b :=
  validated ++ [Render temporary b; Drop temporary (pending (rendered cfg validated b))].
Definition base_trace cfg b :=
  if bool_decide (valid_base b) then
    if promote cfg then stopped else formatted cfg b
  else [Invalid b].

Theorem base_exact cfg b :
  effect_at (to_base (profile cfg) (service cfg) source b) []
    (base_output cfg b) (base_trace cfg b).
Proof.
  unfold base_output, base_trace. destruct (bool_decide (valid_base b)) eqn:Hb.
  - apply bool_decide_eq_true in Hb. destruct (promote cfg) eqn:Hp.
    + rewrite (IndexedResult.valid _ _ _ _ Hb). by apply chain_error_at, promoted.
    + eapply formatted_answer; first exact Hb.
      * exact (acquisition _ Hp).
      * by apply render_exact.
      * by intros last.
  - apply bool_decide_eq_false in Hb. rewrite (IndexedResult.invalid _ _ _ _ Hb).
    intros out after. split.
    + by intros (e & -> & -> & ->).
    + intros [-> ->]. by exists radix_id.
Qed.

(* Trust at entry does not suffice, even when exactly the same source
   reference is returned. The temporary is released only afterward. *)
Definition alias_plan n := Plan n false false AliasSource.

Theorem alias_trace n :
  cutoff <= Z.abs n ->
  let cfg := alias_plan n in
  trusted_decimal (service cfg) [] temporary n /\
  ~canonical_at (service cfg) validated temporary 10 n /\
  effect_at (to_base (profile cfg) (service cfg) source 10) []
    (Returned source) [Invoke; Warn; Render temporary 10; Drop temporary None] /\
  forged <> literal 10 n.
Proof.
  intros Hlarge cfg.
  have Hd : delegated 10 n = true by apply Bool.andb_true_iff; split; last by apply Z.leb_le.
  split; first done. split.
  - intros [Hnative|Htrust]; last done. apply native_iff in Hnative. congruence.
  - split.
    + have H := base_exact cfg 10.
      have Hrender : rendered cfg validated 10 = Returned source.
      { rewrite /rendered. change (delegated 10 (number cfg)) with (delegated 10 n). by rewrite Hd. }
      have Hout : base_output cfg 10 = Returned source by exact Hrender.
      have Htrace : base_trace cfg 10 = [Invoke; Warn; Render temporary 10; Drop temporary None].
      { change (formatted cfg 10 = [Invoke; Warn; Render temporary 10; Drop temporary None]). by rewrite /formatted Hrender. }
      by rewrite Hout Htrace in H.
    + intro He. have Hnul := proj2 (proj2 (BaseRoundTrip.literal_bytes 10 n ltac:(unfold valid_base; lia))).
      rewrite -He in Hnul. apply Hnul. simpl. tauto.
Qed.
