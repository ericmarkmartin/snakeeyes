From Stdlib Require Import List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Text Indexed ParseArgs ParseKeywords
  KeywordCode KeywordFlow KeywordRun.

(* Under the stable-dictionary profile, the only state needed by the
   parser is the list of entries still to be consumed and the countdown
   until a possible lookup failure. This list is a scanner's view.
   Consuming an entry leaves the caller's dictionary unchanged. *)
Section Stable.
  Context {O : Type}.
  Implicit Types (kw : keywords O) (args : list O) (names used : list text).
  Implicit Types (fault : option nat).
  Definition cursor := (keywords O * option nat)%type.

  Definition stable : machine cursor O problem :=
    Machine
      (λ key w, match look key w.1 w.2 with
                | Some (answer,rest,next) => (Returned answer,(rest,next))
                | None => (Raised LookupFailure,w)
                end)
      (λ _ w, w) (λ _ w, w)
      (λ why w, (match why with
        | Problem p => p
        | Leftovers _ => match w.1 with
            | (Some _,_) :: _ => UnknownKeyword
            | _ => NonStringKey end
        end,w)).

  Local Notation eval := (execute stable).
  Definition report_of task w := erase (eval task w).1.

  Lemma take_count key kw :
    match take_named key kw with
    | (Some _,rest) => length kw = S (length rest)
    | (None,rest) => rest = kw
    end.
  Proof.
    induction kw as [|[k v] rest IH]; first done.
    cbn [take_named]. destruct (base.decide _); first done.
    destruct (take_named key rest) as [[x|] tail]; simpl in *; congruence.
  Qed.

  Lemma look_count key kw fault :
    match look key kw fault with
    | Some (Some _,rest,_) => length kw = S (length rest)
    | Some (None,rest,_) => rest = kw
    | None => True
    end.
  Proof.
    have H := take_count key kw.
    destruct key as [|b key], kw as [|e rest], fault as [[|n]|]; try done.
    all: cbn [look]; destruct (take_named _ _) as [[x|] tail] eqn:Ht; rewrite Ht in H; done.
  Qed.

  Lemma probe key keep miss hit kw fault :
    report_of (Lookup key keep miss hit) (kw,fault) =
    match look key kw fault with
    | None => rejected LookupFailure
    | Some (None,rest,next) => report_of miss (rest,next)
    | Some (Some y,rest,next) =>
        if keep then prefix (Some y) (report_of hit (rest,next))
        else report_of hit (rest,next)
    end.
  Proof.
    rewrite /report_of. cbn.
    destruct (look key kw fault) as [[[[x|] tail] next]|]; by destruct keep.
  Qed.

  Lemma duplicates_exact names used kw fault :
    kw <> [] ->
    report_of (duplicates names used) (kw,fault) = ParseKeywords.leftover used kw fault.
  Proof.
    revert fault. destruct kw as [|[kind v] tail]; first done.
    induction used as [|[|b key] used IH]; intros fault H.
    - by destruct kind.
    - by apply IH.
    - cbn [duplicates ParseKeywords.leftover]. rewrite probe.
      have Hc := look_count (b::key) ((kind,v)::tail) fault.
      destruct (look _ _ _) as [[[[x|] rest] next]|]; try done.
      subst rest. by apply IH.
  Qed.
  Lemma leftover_exact names used kw fault :
    report_of (KeywordCode.leftover names used (length kw)) (kw,fault) =
      ParseKeywords.leftover used kw fault.
  Proof.
    destruct kw; [by destruct used|by apply duplicates_exact].
  Qed.

  Lemma report_pos x tail w :
    report_of (Positional x tail) w = prefix (Some x) (report_of tail w).
  Proof. done. Qed.

  Lemma report_skip tail w :
    report_of (Skip tail) w = prefix None (report_of tail w).
  Proof. done. Qed.

  Lemma bind_exact names pending need room args kw used fault :
    report_of (bind names pending need room args (length kw) used) (kw,fault) =
    scan pending need room args kw used fault.
  Proof.
    revert need room args kw used fault.
    induction pending as [|key rest IH]; intros need room args kw used fault;
      cbn [bind scan].
    - apply leftover_exact.
    - destruct args as [|x tail].
      + destruct key as [|b key],kw as [|entry entries]; cbn [length].
        * by destruct need.
        * destruct need; last done. rewrite report_skip. f_equal. apply (IH 0 _ [] (entry::entries)).
        * by destruct need.
        * rewrite probe.
          have Hc := look_count (b::key) (entry::entries) fault.
          destruct (look _ _ _) as [[[[y|] remaining] next]|]; last done.
          -- injection Hc as Hlen. by rewrite Hlen IH.
          -- subst remaining. destruct need; last done. rewrite report_skip. f_equal. apply (IH 0 _ [] (entry::entries)).
      + destruct room; first done. by rewrite report_pos IH.
  Qed.

  Theorem stable_exact p names args kw fault :
    report_of (compile p names args (length kw)) (kw,fault) =
    arrange p names args kw fault.
  Proof.
    rewrite /compile /arrange. destruct (_ <=? _)%nat; last done. apply bind_exact.
  Qed.

  Theorem stable_parse {W E} (m : keyword_model W O E) p names argv keyargs
      w args kw out after :
    (argv ≫= contents (arrays (parser_ops m)) TuplePayload w) = Some args ->
    (match keyargs with
     | None => Some [] | Some d => dictionary m w d
     end) = Some kw ->
    parse_keywords m p names argv keyargs w out after <->
    exists fault trace last, permitted m w fault /\
      run (as_operations stable) (compile p names args (length kw)) (kw,fault) trace last /\
      complete (parser_ops m) (erase trace) w out after.
  Proof.
    intros Hargs Hkw. rewrite /parse_keywords /result Hargs Hkw.
    split.
    - intros (fault & Hf & H). eexists fault, _, _. split; first done.
      split; first apply run_execute. by rewrite -stable_exact in H.
    - intros (fault & trace & last & Hf & Hexec & H). exists fault.
      apply run_iff in Hexec as [-> _]. split; first done. by rewrite -stable_exact.
  Qed.
End Stable.
