From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram Modules ImportCache
  OptionalScope OptionalStatus OptionalCheck CacheStatus CacheAccess CacheConfirmation
  CacheProgram CacheProfile CacheBalance.

(* A deterministic runner for the callback profile. Its correctness
   statements are equivalences. They apply to arbitrary callback state,
   including state that records the complete order of releases. *)
Section Runner.
  Context {S : Type} `{Countable Id}.
  Variable p : CacheProgram.program S Id.
  Local Notation W := (world S Id).
  Local Notation m := (profile p).
  Local Notation release := (CacheProgram.released p).
  Local Notation drop := (release_value (module_ops m)).
  Local Notation next := EffectProgram.bind.
  Local Notation run A := (EffectProgram.program W A Id).
  Local Notation optional := (api_result (option Id) Id).

  Definition read name (w : W) :=
    let d := mapping p w.1 in
    let r := reply id (query p (exact p w.1 d)) mapping_input (d,name) w in
    (r.1,release d (pending r.1) r.2).

  Lemma read_ok name : implements (find m name) (read name).
  Proof.
    intros w. unfold read.
    set d := mapping p w.1.
    apply (find_at m name w _ (reply id (query p (exact p w.1 d))
      mapping_input (d,name) w).2 _); last by intros after.
    unfold d.
    unfold probe_at. change (exact_dict m w (table m w)) with (exact p w.1 (mapping p w.1)).
    destruct (exact p w.1 (mapping p w.1)) eqn:Hex.
    - exact (observe_at id (query p true) mapping_input (mapping p w.1,name) w).
    - exact (observe_at id (query p false) mapping_input (mapping p w.1,name) w).
  Qed.

  Definition maybe (acquire : run (option Id)) (body : Id -> run bool) :=
    next acquire (λ hit, match hit with
      | Some x => cleanup_with release x (body x)
      | None => ret false
      end).

  Lemma maybe_ok acquire body get use :
    implements acquire get -> (∀ x, implements (body x) (use x)) ->
    implements (optional_scope drop acquire body false) (maybe get use).
  Proof.
    intros Hget Huse. apply bind_ok; first done.
    intros [x|]; [apply cleanup_ok, Huse|apply ret_ok].
  Qed.

  Definition test_flag obj :=
    maybe (reply id (attribute p (flag_name p)) (λ _,None) obj)
      (reply (λ _,None) (evaluate p) (λ _,None)).
  Definition test_spec old :=
    maybe (reply id (attribute p (spec_name p)) (λ _,None) old) test_flag.

  Lemma test_ok old : implements (initializing m old) (test_spec old).
  Proof.
    rewrite scoped_initializing. apply maybe_ok.
    - intros w. exact (observe_at id (attribute p (spec_name p)) (λ _,None) old w).
    - intros spec. apply maybe_ok.
      + intros w. exact (observe_at id (attribute p (flag_name p)) (λ _,None) spec w).
      + intros x w. exact (observe_at (λ _,None) (evaluate p) (λ _,None) x w).
  Qed.

  Definition initialize name old := next (test_spec old) (λ needed : bool,
    if needed then next (reply Some (invoke p) (λ _,None) name)
      (λ v, cleanup_with release v (ret tt))
    else ret tt).

  Lemma initialize_ok name old : implements (ensure_initialized m name old) (initialize name old).
  Proof.
    apply bind_ok; first exact (test_ok old).
    intros []; last apply ret_ok. apply bind_ok.
    - intros w. exact (observe_at Some (invoke p) (λ _,None) name w).
    - intros x. apply cleanup_ok, ret_ok.
  Qed.

  Definition again name old := next (initialize name old) (λ _,read name).
  Lemma again_ok name old : implements (read_again m name old) (again name old).
  Proof. apply bind_ok; [apply initialize_ok|intros _; apply read_ok]. Qed.

  Definition finish_with old (seen : optional) (w : W) : optional * W :=
    match seen with
    | Returned None => (Returned None,release old None w)
    | Returned (Some fresh) =>
        match same m fresh old with
        | left _ => (Returned (Some old),release fresh None w)
        | right _ => (Returned None,release old None (release fresh None w))
        end
    | Raised e => (Raised e,trimmed p e (release old (Some e) w))
    end.

  Lemma finish_ok old seen w out after :
    finish m old seen w out after <->
    out = (finish_with old seen w).1 ∧ after = (finish_with old seen w).2.
  Proof.
    destruct seen as [[fresh|]|e]; [|done|].
    - rewrite /finish /retirement /finish_with. destruct (same m fresh old) as [->|Hne]; first done.
      split.
      + intros [-> (mid & -> & ->)]. done.
      + intros [-> ->]. split; first done. by exists (release fresh None w).
    - split.
      + intros [-> (mid & -> & ->)]. done.
      + intros [-> ->]. split; first done. by exists (release old (Some e) w).
  Qed.

  Definition confirm_with name old (w : W) :=
    let seen := again name old w in finish_with old seen.1 seen.2.

  Lemma confirm_ok name old :
    implements (confirm m name old) (confirm_with name old).
  Proof.
    intros w out after. rewrite finish_exact /confirm_with. split.
    - intros (seen & mid & Hread & Hfinish).
      apply (again_ok name old w) in Hread as [-> ->]. by apply finish_ok.
    - intros Hfinish. exists (again name old w).1,(again name old w).2.
      split; [by apply (again_ok name old w)|by apply finish_ok].
  Qed.

  Definition get name := next (read name) (λ hit,
    match hit with
    | None => ret None
    | Some old =>
        match same m old (null_object p) with
        | left _ => ret (Some old)
        | right _ => confirm_with name old
        end
    end).

  Theorem get_ok name : implements (get_module m name) (get name).
  Proof.
    apply bind_ok; first apply read_ok. intros [old|]; last apply ret_ok.
    change (null_object p) with (none_value (module_ops m)).
    destruct (same m old (none_value (module_ops m))); [apply ret_ok|apply confirm_ok].
  Qed.

  Definition classify name (w : W) :=
    let r := get name w in
    (presence_result r.1, match r.1 with
      | Returned (Some obj) => release obj None r.2
      | _ => r.2
      end).

  Theorem classify_ok name w out after :
    status_trace m name w out after <->
    out = (classify name w).1 ∧ after = (classify name w).2.
  Proof.
    rewrite -status_exact /classify. split.
    - intros (r & mid & Hr & -> & Hlast).
      apply (get_ok name w) in Hr as [-> ->]. by destruct (get name w).1 as [[x|]|e].
    - intros [-> ->]. exists (get name w).1,(get name w).2.
      split; first by apply (get_ok name w). by destruct (get name w).1 as [[x|]|e].
  Qed.

  Corollary classify_balanced name w : (classify name w).2.2 = w.2.
  Proof. apply (status_balance p name w (classify name w).1). by apply classify_ok. Qed.
End Runner.
