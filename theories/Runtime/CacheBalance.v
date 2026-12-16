From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects Modules ImportCache OptionalScope
  OptionalCheck CacheAccess CacheConfirmation CacheStatus CacheProgram CacheProfile.

Section Balance.
  Context {S : Type} `{Countable Id}.
  Variable p : program S Id.
  Local Notation W := (world S Id).
  Local Notation m := (profile p).
  Local Notation release := (release_value (module_ops m)).
  Local Notation optional := (api_result (option Id) Id).

  (* Roots here exclude the exception indicator. The latter has its
     own resource and contributes one additional occurrence on error. *)
  Definition balance {A} (item : A -> option Id) (action : effect W A Id) :=
    ∀ w r after, action w r after -> after.2 = register w.2 (issued item r).
  Definition unchanged {A} (action : effect W A Id) :=
    ∀ w r after, action w r after -> after.2 = w.2.

  Lemma observe_balance {A B} (item : B -> option Id) (read : A -> S -> api_result B Id * S) a :
    balance item (observe item read (λ _,None) a).
  Proof. intros w r after Heq. injection Heq as -> ->. done. Qed.

  Lemma release_count x err w after :
    release x err w after -> after.2 = w.2 ∖ {[+ x +]}.
  Proof. by intros ->. Qed.

  Lemma scope_balance {A} first (use : Id -> effect W A Id) fallback :
    balance id first -> (∀ x, unchanged (use x)) ->
    unchanged (optional_scope release first use fallback).
  Proof.
    intros Hget Huse w r after ([[x|]|e] & mid & Hread & Hnext).
    - destruct Hnext as (last & Hcall & Hdrop). apply release_count in Hdrop.
      rewrite Hdrop (Huse _ _ _ _ Hcall) (Hget _ _ _ Hread) /=. multiset_solver.
    - destruct Hnext as [_ ->]. exact (Hget _ _ _ Hread).
    - destruct Hnext as [_ ->]. exact (Hget _ _ _ Hread).
  Qed.

  Lemma lookup_balance name : balance id (find m name).
  Proof.
    intros w r after (seen & Hprobe & Hdrop).
    have Hseen : seen.2 = register (w.2 ⊎ {[+ table m w +]}) (issued id r).
    { unfold probe in Hprobe. destruct (exact_dict m w (table m w)).
      - change (item_query p true (table m w,name) w r seen) in Hprobe.
        injection Hprobe as -> ->. done.
      - change (item_query p false (table m w,name) w r seen) in Hprobe.
        injection Hprobe as -> ->. done. }
    apply release_count in Hdrop. rewrite Hdrop Hseen.
    destruct (issued id r); simpl; multiset_solver.
  Qed.

  Lemma initializing_balance old : unchanged (initializing m old).
  Proof.
    rewrite scoped_initializing. apply scope_balance.
    - exact (observe_balance id (attribute p (spec_name p)) old).
    - intros spec. apply scope_balance.
      + exact (observe_balance id (attribute p (flag_name p)) spec).
      + intros x w out after Hcall.
        change (flag p x w out after) in Hcall. injection Hcall as -> ->.
        simpl. by destruct (evaluate p x w.1).1.
  Qed.

  Lemma wait_balance name : unchanged (chain (wait m name) (discard m)).
  Proof.
    intros w out after ([x|e] & called & Hwait & Hrest).
    - destruct Hrest as (mid & [-> ->] & Hd). apply release_count in Hd.
      rewrite Hd (observe_balance Some (invoke p) name w (Returned x) called Hwait) /=.
      multiset_solver.
    - destruct Hrest as [_ ->]. exact (observe_balance Some (invoke p) name w (Raised e) called Hwait).
  Qed.

  Lemma ensure_balance name old : unchanged (ensure_initialized m name old).
  Proof.
    intros w out after ([[]|e] & mid & Htest & Hnext).
    - by rewrite (wait_balance _ _ _ _ Hnext) (initializing_balance _ _ _ _ Htest).
    - destruct Hnext as [_ ->]. by apply (initializing_balance _ _ _ _ Htest).
    - destruct Hnext as [_ ->]. by apply (initializing_balance _ _ _ _ Htest).
  Qed.

  Lemma reread_balance name old : balance id (read_again m name old).
  Proof.
    intros w out after ([[]|e] & mid & Hinit & Hnext).
    - by rewrite (lookup_balance _ _ _ _ Hnext) (ensure_balance _ _ _ _ _ Hinit).
    - destruct Hnext as [-> ->]. exact (ensure_balance _ _ _ _ _ Hinit).
  Qed.

  (* The original object is already present once when confirmation
     begins. On identity it survives. On every other exit it is consumed. *)
  Lemma confirm_balance name old w out after rs :
    w.2 = rs ⊎ {[+ old +]} -> confirm m name old w out after ->
    after.2 = register rs (issued id out).
  Proof.
    intros Hbase Hcall. apply finish_exact in Hcall as (seen & mid & Hread & Hfinish).
    have Hmid := reread_balance _ _ _ _ _ Hread. rewrite Hbase in Hmid.
    destruct seen as [[fresh|]|e].
    - rewrite /finish /retirement in Hfinish. destruct (same m fresh old) as [->|Hne].
      + destruct Hfinish as [-> Hd]. apply release_count in Hd.
        rewrite Hd Hmid /=. multiset_solver.
      + destruct Hfinish as [-> (last & Hfirst & Hlast)].
        apply release_count in Hfirst. apply release_count in Hlast.
        rewrite Hlast Hfirst Hmid /=. multiset_solver.
    - destruct Hfinish as [-> Hd]. apply release_count in Hd.
      rewrite Hd Hmid /=. multiset_solver.
    - destruct Hfinish as [-> (last & Hd & ->)]. apply release_count in Hd.
      change (last.2 = rs). rewrite Hd Hmid /=. multiset_solver.
  Qed.

  Theorem get_balance name : balance id (get_module m name).
  Proof.
    intros w out after ([[old|]|e] & mid & Hget & Hnext).
    - destruct (same m old (none_value (module_ops m))).
      + destruct Hnext as [-> ->]. exact (lookup_balance _ _ _ _ Hget).
      + exact (confirm_balance name old mid out after w.2 (lookup_balance _ _ _ _ Hget) Hnext).
    - destruct Hnext as [-> ->]. exact (lookup_balance _ _ _ _ Hget).
    - destruct Hnext as [-> ->]. exact (lookup_balance _ _ _ _ Hget).
  Qed.

  Theorem status_balance name w out after :
    status_trace m name w out after -> after.2 = w.2.
  Proof.
    intros Hcall. apply status_exact in Hcall as ([[x|]|e] & mid & Hget & _ & Hlast).
    - apply release_count in Hlast. rewrite Hlast (get_balance _ _ _ _ Hget) /=.
      multiset_solver.
    - simpl in Hlast. subst. exact (get_balance _ _ _ _ Hget).
    - simpl in Hlast. subst. exact (get_balance _ _ _ _ Hget).
  Qed.
End Balance.
