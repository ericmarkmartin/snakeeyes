From Stdlib Require Import List ZArith Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram EffectTrace Text Codecs
  PathConversion PathDispatch PathEncoding PathLookup PathGraph.

(* A finite filesystem profile with UTF-8 and surrogateescape.
   U+DCFF round-trips the otherwise invalid byte FF. The high surrogate
   U+D800 has no surrogateescape encoding. *)
Definition raw_text : text := [120%Z;56575%Z].
Definition raw_bytes : text := [120%Z;255%Z].
Definition zero : text := [120%Z;0%Z;121%Z].
Definition unsupported : text := [55296%Z].
Definition fresh : text := [110%Z;101%Z;119%Z].

Definition unicode x :=
  if Nat.eqb x escaped_text then Some raw_text else
  if Nat.eqb x nul_text then Some zero else
  if Nat.eqb x invalid_text then Some unsupported else
  if Nat.eqb x new_text then Some fresh else None.
Definition binary x :=
  if Nat.eqb x escaped_bytes then Some raw_bytes else
  if Nat.eqb x nul_bytes then Some zero else
  if Nat.eqb x new_bytes then Some fresh else None.

Definition result kind (input : text) : api_result nat nat :=
  match kind with
  | BytesPath =>
      if bool_decide (input = raw_text) then Returned escaped_bytes else
      if bool_decide (input = zero) then Returned nul_bytes else
      if bool_decide (input = fresh) then Returned new_bytes else Raised codec_error
  | TextPath =>
      if bool_decide (input = raw_bytes) then Returned escaped_text else
      if bool_decide (input = zero) then Returned nul_text else
      if bool_decide (input = fresh) then Returned new_text else Raised codec_error
  end.
Definition work kind input w := (result kind input,emit w (Transcode kind)).

Definition texts : text_model scene nat nat := {|
  payload := λ _ x, unicode x;
  exact_string := λ _ _, false;
  utf8_cache := λ _ _, None;
  utf8_cache_plain := ltac:(intros;discriminate);
  make_text := λ _ _ _ _, False;
  fail_text := λ _ _ _ _, False;
  xid_start := λ _, false; xid_continue := λ _, false
|}.

Definition cm : codec_model scene nat nat := {|
  strings := texts;
  buffer := λ k _ x, match k with Bytes => binary x | ByteArray => None end;
  strict_handler := λ _ _ _, False;
  encode_effect := λ scheme errors x w out after,
    scheme = Filesystem /\ errors = None /\
    ∃ data, unicode x = Some data /\ related (work BytesPath data) w out after;
  decode_effect := λ scheme errors data w out after,
    scheme = Filesystem /\ errors = None /\ related (work TextPath data) w out after;
  copy_effect := λ _ _ _ _ _, False
|}.

Definition model : path_model scene nat nat := {|
  codecs := cm;
  special := lookup_path attrs absent;
  invoke := λ f, related (body f);
  release := released free;
  fail := λ why old, reported (report why old);
  utf8_escape := λ _, true
|}.

Lemma result_view kind input y :
  result kind input = Returned y ->
  ∃ data, (∀ w, view model w y = Some (kind,data)) /\ valid_text data /\
    (∀ w, compatible model kind w input data).
Proof.
  rewrite /result. destruct kind; repeat case_bool_decide;
    intros Hr; try discriminate; injection Hr as <-; subst.
  all: eexists; split; first by intros; reflexivity.
  all: split; [repeat constructor; unfold codepoint; lia|].
  all: intros w _; vm_compute; repeat split; intros; congruence.
Qed.

Lemma source_text x w data :
  view model w x = Some (TextPath,data) -> unicode x = Some data.
Proof.
  change (match unicode x with
          | Some s => Some (TextPath,s)
          | None => option_map (λ bs, (BytesPath,bs)) (binary x)
          end = Some (TextPath,data) -> unicode x = Some data).
  destruct (unicode x), (binary x); simpl; congruence.
Qed.

Lemma decode_ok input w :
  decode_call cm Filesystem None input w (result TextPath input) (emit w (Transcode TextPath)).
Proof.
  split; first done. destruct (result TextPath input) as [y|e] eqn:Hresult; last done.
  destruct (result_view _ _ _ Hresult) as (data & Hv & Hvalid & _).
  specialize (Hv w). apply source_text in Hv. exists data. split; [by split|done].
Qed.
Lemma encode_ok x input w :
  unicode x = Some input ->
  encode cm Filesystem None x input w (result BytesPath input) (emit w (Transcode BytesPath)).
Proof.
  intros Hx. split.
  - split; first done. split; first done. by exists input.
  - destruct (result BytesPath input) as [y|e] eqn:Hresult; last done.
    destruct (result_view _ _ _ Hresult) as (data & Hv & _).
    specialize (Hv w). exists data. split; last done.
    change (binary y = Some data).
    rewrite /view /model /cm /texts /= in Hv.
    by destruct (unicode y), (binary y); simpl in Hv; congruence.
Qed.

Theorem work_exact kind path source input w :
  source <> kind -> view model w path = Some (source,input) ->
  effect_at (transcode model kind path input) w
    (work kind input w).1 (work kind input w).2.
Proof.
  intros Hkind Hpath out after. split.
  - destruct kind; intros [Hcore _].
    + by destruct Hcore as (_ & _ & Hstep).
    + destruct source; last done.
      destruct Hcore as (_ & _ & data & Hx & Hstep).
      rewrite (source_text _ _ _ Hpath) in Hx. by injection Hx as <-.
  - intros [-> ->]. destruct kind.
    + apply decode_ok.
    + destruct source; last done. apply encode_ok. by apply (source_text _ w).
Qed.

Lemma authorized kind : valid_transcode model kind.
Proof.
  intros path source input w y built ready Hkind Hpath Hrun _.
  apply (work_exact _ _ _ _ _ Hkind Hpath) in Hrun as [Hresult _].
  destruct (result_view _ _ _ (eq_sym Hresult)) as (data & Hv & _ & Hpolicy).
  exists data. split; first apply Hv. split; [apply Hv|apply Hpolicy].
Qed.
