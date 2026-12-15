From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Truth Text Indexed BufferAccess
  ParseArgs ParseKeywords ParseUnits ParseSchedule ParseSparse ParseGuards ParseScalars
  ParseStrings ParseViews ParseChoice ParsePinned.
Local Open Scope Z_scope.

Definition limits := Pattern 1 1 1.
Definition fields {O} (g : guard O) : list (format + scalar + guard O) :=
  [inl (inl TextBuffer);inr g;inl (inr Predicate)].

Definition supplied {O} (duplicate : option O) (z : O) : keywords O :=
  match duplicate with
  | None => [(Some [122],z)]
  | Some v => [(Some [120],v);(Some [122],z)]
  end.

(* A lookup can fail before the truth test or at the final duplicate
   check. In either case the first positional unit is visited. *)
Inductive lookup_path :=
| BeforeTest (skipped : bool)
| AfterTest (last : api_result unit problem).

Definition path_for {O} (duplicate : option O) (fault : option nat) :=
  match fault with
  | Some 0%nat => BeforeTest false
  | Some 1%nat => BeforeTest true
  | _ => AfterTest
      (match duplicate, fault with
       | None,_ => Returned tt
       | Some _,Some 2%nat => Raised LookupFailure
       | Some _,_ => Raised DuplicateArgument
       end)
  end.

Definition order {O} (x z : O) path : ParseArgs.report O problem :=
  match path with
  | BeforeTest skip => Report (if skip then [Some x;None] else [Some x]) (Raised LookupFailure)
  | AfterTest last => Report [Some x;None;Some z] last
  end.

Lemma arrangement {O} x (dup : option O) z fault :
  arrange limits sparse_names [x] (supplied dup z) fault = order x z (path_for dup fault).
Proof. by destruct dup, fault as [[|[|[|n]]]|]. Qed.

Lemma names_valid : ParseKeywords.signature limits sparse_names.
Proof.
  split; first done. exists 0%nat,sparse_names. split; first done.
  split; first apply Nat.le_0_l. split.
  - apply (bool_decide_unpack _). done.
  - repeat constructor; done.
Qed.

Section Run.
  Context {W O B K T E : Type}.
  Variable kw : keyword_model W O E.
  Variable vm : view_model W O B K T E.
  Variable sm : scalar_model W O E.
  Variable gm : guard_model W O E.
  Local Notation family := (choice (buffers vm) (scalars sm)).
  Local Notation model := (choice family (guarded gm)).
  Local Notation access := (exports (sources vm)).
  Local Notation diagnose := (raise (parser_ops kw)).
  Local Notation output := (view T O B + Z + W * O)%type.
  Local Notation slot := (λ i, inl (inl (Exported i)) : output).
  Local Notation word := (λ b, inl (inr (truth_int IsTrue b)) : output).

  Inductive transaction x z w : lookup_path -> answer output E -> W -> Prop :=
  | NoView path e after :
      acquire access x 0 w (Raised e) after ->
      transaction x z w path (Answer [Refused;Unchanged;Unchanged] (Raised e)) after
  | Early skip i acquired e failed after :
      acquire access x 0 w (Returned i) acquired ->
      diagnose LookupFailure acquired e failed -> release access i (Some e) failed after ->
      transaction x z w (BeforeTest skip)
        (Answer [Disposed (slot i);Unchanged;Unchanged] (Raised e)) after
  | TestRaised last i acquired e failed after :
      acquire access x 0 w (Returned i) acquired ->
      truth sm z acquired (Raised e) failed -> release access i (Some e) failed after ->
      transaction x z w (AfterTest last)
        (Answer [Disposed (slot i);Unchanged;Refused] (Raised e)) after
  | Late why i acquired b ready e failed after :
      acquire access x 0 w (Returned i) acquired ->
      truth sm z acquired (Returned b) ready -> diagnose why ready e failed ->
      release access i (Some e) failed after ->
      transaction x z w (AfterTest (Raised why))
        (Answer [Disposed (slot i);Unchanged;Stored (word b)] (Raised e)) after
  | Success i acquired b after :
      acquire access x 0 w (Returned i) acquired ->
      truth sm z acquired (Returned b) after ->
      transaction x z w (AfterTest (Returned tt))
        (Answer [Stored (slot i);Unchanged;Stored (word b)] (Returned tt)) after.

  Lemma acquire_step x w out after :
    route vm TextBuffer x w = Request false ->
    advance model (inl (inl TextBuffer)) x w out after <->
    exists r, acquire access x 0 w r after /\
      out = match r with
            | Returned i => Returned (slot i,true)
            | Raised e => Raised (None,e)
            end.
  Proof.
    intros Hr. rewrite left_step. split.
    - intros (u & H & ->). apply (buffer_unit vm sm _ _ _ _ Hr) in H as ([i|e] & Ha & ->).
      + by exists (Returned i).
      + by exists (Raised e).
    - intros ([i|e] & Ha & ->).
      + exists (Returned (inl (Exported i),true)). split; last done.
        apply buffer_unit; first done. by exists (Returned i).
      + exists (Raised (None,e)). split; last done.
        apply buffer_unit; first done. by exists (Raised e).
  Qed.

  Lemma predicate_step z w out after :
    advance model (inl (inr Predicate)) z w out after <->
    exists r, truth sm z w r after /\
      out = match r with
            | Returned b => Returned (word b,false)
            | Raised e => Raised (None,e)
            end.
  Proof.
    rewrite left_step. split.
    - intros (u & H & ->). apply truth_unit in H as ([b|e] & Ht & ->).
      + by exists (Returned b).
      + by exists (Raised e).
    - intros ([b|e] & Ht & ->).
      + exists (Returned (inr (truth_int IsTrue b),false)). split; last done.
        apply truth_unit. by exists (Returned b).
      + exists (Raised (None,e)). split; last done.
        apply truth_unit. by exists (Raised e).
  Qed.

  Lemma run_order g x z w path r after :
    route vm TextBuffer x w = Request false ->
    scheduled model diagnose (fields g) (order x z path) w r after <->
    transaction x z w path r after.
  Proof.
    intros Hr. split.
    - intros (ps & seen & ready & out & failed & Hscan & Hlate & Hdone & ->).
      destruct path as [skip|last].
      + destruct skip;
          inversion Hscan as [|? ? ? ? ? ? ? ? Ha|? ? ? ? ? u k acquired ? ? ? Ha Htail]; subst;
          apply (acquire_step _ _ _ _ Hr) in Ha as ([i|err] & Hget & He); try discriminate;
          injection He as -> ->.
        * destruct Hlate as [-> ->]. cbn in Hdone. subst. by constructor.
        * inversion Htail; subst. destruct Hlate as (e & -> & Hraise).
          destruct Hdone as (last & Hdrop & ->). by eapply Early; eauto.
        * destruct Hlate as [-> ->]. cbn in Hdone. subst. by constructor.
        * inversion Htail; subst. destruct Hlate as (e & -> & Hraise).
          destruct Hdone as (last & Hdrop & ->). by eapply Early; eauto.
      + inversion Hscan as [|? ? ? ? ? ? ? ? Ha|? ? ? ? ? u k acquired ? ? ? Ha Htail]; subst;
          apply (acquire_step _ _ _ _ Hr) in Ha as ([i|err] & Hget & He); try discriminate;
          injection He as -> ->.
        * destruct Hlate as [-> ->]. cbn in Hdone. subst. by constructor.
        * inversion Htail as [|? ? ? ? ? ? ? ? Hb|? ? ? ? ? y f tested ? ? ? Hb Hrest]; subst;
            apply predicate_step in Hb as ([b|err] & Htest & He'); try discriminate;
            injection He' as -> ->.
          -- destruct Hlate as [-> ->]. destruct Hdone as (last' & Hdrop & ->).
             by eapply TestRaised; eauto.
          -- inversion Hrest; subst. destruct last as [[]|why].
             ++ destruct Hlate as [-> ->]. cbn in Hdone. subst. by eapply Success; eauto.
             ++ destruct Hlate as (e & -> & Hraise). destruct Hdone as (last' & Hdrop & ->).
                by eapply Late; eauto.
    - intros H. inversion H as [p e end' Hget | skip i mid e failed end' Hget Hraise Hdrop |
        last i mid e failed end' Hget Htest Hdrop | why i mid b ready e failed end' Hget Htest Hraise Hdrop |
        i mid b end' Hget Htest]; subst.
      + destruct path as [[]|last].
        * exists [FailedAt None;Skipped],(Raised e),after,(Raised e),after.
          split; last done. constructor. apply acquire_step; first done. by exists (Raised e).
        * exists [FailedAt None;Skipped;Skipped],(Raised e),after,(Raised e),after.
          split; last done. constructor. apply acquire_step; first done. by exists (Raised e).
        * exists [FailedAt None;Skipped],(Raised e),after,(Raised e),after.
          split; last done. constructor. apply acquire_step; first done. by exists (Raised e).
      + destruct skip.
        * exists [Wrote (slot i) true;Skipped],(Returned tt),mid,(Raised e),failed.
          split; [|split; [by exists e|split; [by exists after|done]]].
          econstructor 3; last constructor. apply acquire_step; first done. by exists (Returned i).
        * exists [Wrote (slot i) true;Skipped;Skipped],(Returned tt),mid,(Raised e),failed.
          split; [|split; [by exists e|split; [by exists after|done]]].
          econstructor 3; last constructor. apply acquire_step; first done. by exists (Returned i).
      + exists [Wrote (slot i) true;FailedAt None],(Raised e),failed,(Raised e),failed.
        split; [|split; [done|split; [by exists after|done]]].
        econstructor 3 with (mid:=mid); first by apply acquire_step; [done|exists (Returned i)].
        constructor. apply predicate_step. by exists (Raised e).
      + exists [Wrote (slot i) true;Wrote (word b) false],(Returned tt),ready,(Raised e),failed.
        split; [|split; [by exists e|split; [by exists after|done]]].
        econstructor 3 with (mid:=mid); first by apply acquire_step; [done|exists (Returned i)].
        econstructor 3; last constructor. apply predicate_step. by exists (Returned b).
      + exists [Wrote (slot i) true;Wrote (word b) false],(Returned tt),after,(Returned tt),after.
        split; last done.
        econstructor 3 with (mid:=mid); first by apply acquire_step; [done|exists (Returned i)].
        econstructor 3; last constructor. apply predicate_step. by exists (Returned b).
  Qed.

  Theorem parsed g t d x dup z w r after :
    Indexed.contents (arrays (parser_ops kw)) TuplePayload w t = Some [x] ->
    dictionary kw w d = Some (supplied dup z) ->
    route vm TextBuffer x w = Request false ->
    ParseSparse.parse kw model limits (fields g) sparse_names (Some t) (Some d) w r after <->
    exists fault, ParseKeywords.permitted kw w fault /\ transaction x z w (path_for dup fault) r after.
  Proof.
    intros Ht Hd Hr.
    have Hplan fault : ParseSparse.plan kw limits sparse_names (Some t) (Some d) w fault =
        order x z (path_for dup fault).
    { have Hxs : (Some t ≫= Indexed.contents (arrays (parser_ops kw)) TuplePayload w) = Some [x] by done.
      by rewrite /ParseSparse.plan /ParseKeywords.result Hxs Hd arrangement. }
    split.
    - intros (s & (fault & Hf & ->) & H). exists fault. split; first done.
      by rewrite Hplan run_order in H.
    - intros (fault & Hf & H). exists (ParseSparse.plan kw limits sparse_names (Some t) (Some d) w fault).
      split; first by exists fault. by rewrite Hplan run_order.
  Qed.
End Run.
