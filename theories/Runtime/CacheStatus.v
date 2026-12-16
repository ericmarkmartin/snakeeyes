From Stdlib Require Import ssreflect.
From stdpp Require Import base tactics.
From SnakeEyes.Runtime Require Import Result Effects Modules ImportCache OptionalCheck.

Section Recheck.
  Context {W O P E : Type}.
  Variable m : cache W O P E.
  Local Notation ops := (module_ops m).
  Local Notation release := (release_value ops).
  Local Notation drop := (λ x, release x None).
  Implicit Types (old fresh : O) (w after : W).

  (* A release can run a finalizer. It preserves the return tag of
     an already successful operation, but may change the world. *)
  Lemma drop_success {A} (v : A) x w out after :
    cleanup release x (succeed v) w out after <->
    out = Returned v ∧ drop x w after.
  Proof.
    split.
    - intros (mid & [-> ->] & H). by split.
    - intros [-> H]. by exists w.
  Qed.

  Definition retirement old checked w (out : api_result (option O) E) after :=
    match checked with
    | None => out = Returned None ∧ drop old w after
    | Some fresh =>
        match same m fresh old with
        | left _ => out = Returned (Some old) ∧ drop old w after
        | right _ => out = Returned None ∧ ∃ mid, drop fresh w mid ∧ drop old mid after
        end
    end.

  Lemma recheck_exact old checked w out after :
    recheck m old checked w out after <-> retirement old checked w out after.
  Proof.
    destruct checked as [fresh|]; last by apply drop_success.
    unfold recheck, retirement. destruct (same m fresh old) as [->|Hdiff].
    - apply drop_success.
    - split.
      + intros (r & mid & Hfirst & Hsecond).
        unfold discard in Hfirst. apply drop_success in Hfirst as [-> Hfirst].
        apply drop_success in Hsecond as [-> Hsecond]. split; first done. by exists mid.
      + intros [-> (mid & Hfirst & Hsecond)].
        exists (Returned tt),mid. split.
        * unfold discard. by apply drop_success.
        * by apply drop_success.
  Qed.

  Lemma recheck_no_error old checked w e after :
    ¬ recheck m old checked w (Raised e) after.
  Proof.
    rewrite recheck_exact /retirement. destruct checked as [fresh|]; last by intros [H _].
    by destruct (same m fresh old); intros [H _].
  Qed.

  Variable name : O.
  Local Notation read := (find m name).
  Local Notation init := (ensure_initialized m name).

  Lemma confirmed old w answer after :
    confirm m name old w (Returned answer) after <->
      ∃ ready checked observed,
        init old w (Returned tt) ready ∧ read ready (Returned checked) observed ∧
        retirement old checked observed (Returned answer) after.
  Proof.
    split.
    - intros (mid & Htrace & ->). rewrite chain_returned in Htrace.
      destruct Htrace as ([] & ready & Hinit & Hread).
      rewrite chain_returned in Hread. destruct Hread as (checked & observed & Hread & Hdrop).
      exists ready,checked,observed. by rewrite -recheck_exact.
    - intros (ready & checked & observed & Hinit & Hread & Hdrop).
      exists after. split; last done. apply chain_returned. exists tt,ready. split; first done.
      apply chain_returned. exists checked,observed. by rewrite recheck_exact.
  Qed.

  Definition confirmation_failure old w e after :=
    ∃ fault released,
      (init old w (Raised e) fault ∨ ∃ ready,
        init old w (Returned tt) ready ∧ read ready (Raised e) fault) ∧
      release old (Some e) fault released ∧ trim m e released after.

  Lemma confirmation_error old w e after :
    confirm m name old w (Raised e) after <-> confirmation_failure old w e after.
  Proof.
    split.
    - intros (fault & Htrace & released & Hdrop & Htrim). exists fault,released.
      split; last done. rewrite chain_raised in Htrace.
      destruct Htrace as [Hinit|([] & ready & Hinit & Hread)]; first by left.
      right. exists ready. split; first done.
      rewrite chain_raised in Hread. destruct Hread as [Hread|(checked & mid & Hread & Hbad)];
        first done. exfalso. by eapply recheck_no_error; eassumption.
    - intros (fault & released & Htrace & Hdrop & Htrim). exists fault.
      split; last by exists released. apply chain_raised.
      destruct Htrace as [Hinit|(ready & Hinit & Hread)]; first by left.
      right. exists tt,ready. split; first done. apply chain_raised. by left.
  Qed.
End Recheck.


Section Result.
  Context {W O P E : Type}.
  Variable m : cache W O P E.
  Variable name : O.
  Local Notation ops := (module_ops m).
  Local Notation none := (none_value ops).
  Local Notation release := (release_value ops).
  Local Notation drop := (λ x, release x None).
  Local Notation read := (find m name).
  Local Notation init := (ensure_initialized m name).
  Local Notation check := (check_action release (get_module m name)).

  (* A cached Python None skips initialization and is released once.
     Otherwise the revalidated occurrence is released inside the API
     and the caller releases the remaining occurrence. *)
  Definition hit w after :=
    (∃ held, read w (Returned (Some none)) held ∧ drop none held after) ∨
    ∃ old first ready checked held, old ≠ none ∧
      read w (Returned (Some old)) first ∧ init old first (Returned tt) ready ∧
      read ready (Returned (Some old)) checked ∧
      drop old checked held ∧ drop old held after.

  Lemma hit_exact w after : check w (Returned true) after <-> hit w after.
  Proof.
    rewrite found. split.
    - intros (x & held & Hget & Hlast). unfold get_module in Hget.
      rewrite chain_returned in Hget. destruct Hget as ([old|] & first & Hread & Hget);
        last by destruct Hget as [Hbad _].
      destruct (same m old none) as [->|Hobj].
      + destruct Hget as [Htag ->]. injection Htag as ->. left. by exists first.
      + apply confirmed in Hget as (ready & [y|] & checked & Hinit & Hcheck & Hretire);
          last by destruct Hretire as [Hbad _].
        unfold retirement in Hretire.
        destruct (same m y old) as [->|Hne]; last by destruct Hretire as [Hbad _].
        destruct Hretire as [Htag Hdrop]. injection Htag as ->.
        right. by exists old,first,ready,checked,held.
    - intros [(held & Hread & Hlast)|
        (old & first & ready & checked & held & Hobj & Hread & Hinit & Hcheck & Hdrop & Hlast)].
      + exists none,held. split; last done. apply chain_returned.
        exists (Some none),held. split; first done. destruct (same m none none); [done|congruence].
      + exists old,held. split; last done. apply chain_returned.
        exists (Some old),first. split; first done. destruct (same m old none); first congruence.
        apply confirmed. exists ready,(Some old),checked. unfold retirement.
        destruct (same m old old); [done|congruence].
  Qed.

  (* A reentrant replacement is consumed before the object from the
     first read. Removing the entry needs only the latter release. *)
  Definition miss w after :=
    read w (Returned None) after ∨
    ∃ old first ready, old ≠ none ∧ read w (Returned (Some old)) first ∧
      init old first (Returned tt) ready ∧
      ((∃ checked, read ready (Returned None) checked ∧ drop old checked after) ∨
       ∃ fresh checked mid, fresh ≠ old ∧ read ready (Returned (Some fresh)) checked ∧
         drop fresh checked mid ∧ drop old mid after).

  Lemma miss_exact w after : check w (Returned false) after <-> miss w after.
  Proof.
    rewrite missing /get_module chain_returned. split.
    - intros ([old|] & first & Hread & Hget); last by destruct Hget as [_ ->]; left.
      destruct (same m old none) as [->|Hobj]; first by destruct Hget as [Hbad _].
      apply confirmed in Hget as (ready & [fresh|] & checked & Hinit & Hcheck & Hretire);
        right; exists old,first,ready; split_and!; try done.
      + unfold retirement in Hretire.
        destruct (same m fresh old) as [->|Hne]; first by destruct Hretire as [Hbad _].
        destruct Hretire as [_ (mid & Hfresh & Hold)]. right. by exists fresh,checked,mid.
      + destruct Hretire as [_ Hdrop]. left. by exists checked.
    - intros [Hmiss|(old & first & ready & Hobj & Hread & Hinit & Hresult)].
      + by exists None,after.
      + exists (Some old),first. split; first done. destruct (same m old none); first congruence.
        apply confirmed.
        destruct Hresult as [(checked & Hcheck & Hdrop)|
          (fresh & checked & mid & Hne & Hcheck & Hfresh & Hold)].
        * by exists ready,None,checked.
        * exists ready,(Some fresh),checked. unfold retirement.
          destruct (same m fresh old); first congruence. split_and!; try done. by exists mid.
  Qed.

  Definition fault w e after :=
    read w (Raised e) after ∨
    ∃ old first, old ≠ none ∧ read w (Returned (Some old)) first ∧
      confirmation_failure m name old first e after.

  Lemma fault_exact w e after : check w (Raised e) after <-> fault w e after.
  Proof.
    rewrite failed /get_module chain_raised. split.
    - intros [Hbad|([old|] & first & Hread & Hget)]; first by left.
      2: by destruct Hget as [Hbad _].
      destruct (same m old none) as [->|Hobj]; first by destruct Hget as [Hbad _].
      apply confirmation_error in Hget. right. by exists old,first.
    - intros [Hbad|(old & first & Hobj & Hread & Hget)]; first by left.
      right. exists (Some old),first. split; first done.
      destruct (same m old none); first congruence. by apply confirmation_error.
  Qed.

  Definition status_trace w out after :=
    match out with
    | Returned true => hit w after
    | Returned false => miss w after
    | Raised e => fault w e after
    end.

  Theorem status_exact w out after : check w out after <-> status_trace w out after.
  Proof.
    destruct out as [[|]|e]; [apply hit_exact|apply miss_exact|apply fault_exact].
  Qed.
End Result.
