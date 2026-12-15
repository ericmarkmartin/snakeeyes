From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text.

(* The writer's initialized prefix is private. A write may allocate,
   take a reference to an existing string, or fail. The optional
   source identifies an object the implementation could retain.
   On success the next instruction sees the new prefix. On failure
   only disposal is required, even after a partial buffer write. *)
Record writer (W O E : Type) := Writer {
  append : text -> option O -> text -> effect W unit E;
  finish : text -> effect W O E;
  discard : text -> E -> W -> W -> Prop
}.
Arguments Writer {W O E} _ _ _.
Arguments append {W O E} _.
Arguments finish {W O E} _.
Arguments discard {W O E} _.

Definition instruction W E := text -> effect W text E.

Section Writer.
  Context {W O E : Type}.
  Variable m : writer W O E.
  Local Notation task := (instruction W E).

  Definition put source s : task := λ prefix w out final,
    exists result, append m prefix source s w result final /\
      out = match result with Returned _ => Returned s | Raised e => Raised e end.

  Fixpoint run (jobs : list task) (prefix : text) : effect W O E :=
    match jobs with
    | [] => finish m prefix
    | job :: tail => λ w out final, exists r mid, job prefix w r mid /\
        match r with
        | Returned s => run tail (prefix ++ s) mid out final
        | Raised e => out = Raised e /\ discard m prefix e mid final
        end
    end.

  Definition format jobs := run jobs [].

  (* Record exactly the completed prefix. The failing job is kept
     separate because it can include a callback and a release. *)
  Inductive completed : list task -> text -> W -> text -> W -> Prop :=
  | Empty prefix w : completed [] prefix w prefix w
  | More job tail prefix w s mid result final :
      job prefix w (Returned s) mid -> completed tail (prefix ++ s) mid result final ->
      completed (job :: tail) prefix w result final.

  Theorem success jobs prefix w x final :
    run jobs prefix w (Returned x) final <->
    exists content mid, completed jobs prefix w content mid /\
      finish m content mid (Returned x) final.
  Proof.
    revert prefix w. induction jobs as [|job tail IH]; intros prefix w; split.
    - intros H. exists prefix,w. split; [constructor|done].
    - intros (content & mid & H & Hfinish). by inversion H; subst.
    - intros ([s|e] & mid & Hjob & H); last by destruct H as [H _].
      apply IH in H as (content & done & Htail & Hfinish).
      exists content,done. split; [econstructor; eauto|done].
    - intros (content & mid & H & Hfinish). inversion H; subst.
      eexists (Returned _),_. split; first eassumption. apply IH. by exists content,mid.
  Qed.

  Theorem failure jobs prefix w e final :
    run jobs prefix w (Raised e) final <->
    (exists content mid, completed jobs prefix w content mid /\ finish m content mid (Raised e) final) \/
    (exists before job after content ready failed,
      jobs = before ++ job :: after /\ completed before prefix w content ready /\
      job content ready (Raised e) failed /\ discard m content e failed final).
  Proof.
    split.
    - revert prefix w. induction jobs as [|first tail IH]; intros prefix w H.
      + left. exists prefix,w. split; [constructor|done].
      + destruct H as ([s|err] & mid & Hjob & H).
        * apply IH in H as [(content & done & Hrest & Hfin)|
            (before & job & after & content & ready & failed & -> & Hrest & Hfail & Hdrop)].
          -- left. exists content,done. split; [econstructor; eauto|done].
          -- right. exists (first::before),job,after,content,ready,failed.
             split; first done. split; [econstructor; eauto|done].
        * destruct H as [[= ->] Hdrop]. right.
          exists [],first,tail,prefix,w,mid. split; first done. split; [constructor|done].
    - intros [(content & mid & H & Hfin)|
        (before & job & after & content & ready & failed & -> & H & Hfail & Hdrop)].
      + induction H; first done. eexists (Returned _),_. split; first eassumption. by apply IHcompleted.
      + induction H; first by exists (Raised e),failed.
        eexists (Returned _),_. split; first eassumption. by apply IHcompleted.
  Qed.

  Lemma known_write source s prefix w out final :
    put source s prefix w out final <->
    (out = Returned s /\ append m prefix source s w (Returned tt) final) \/
    (exists e, out = Raised e /\ append m prefix source s w (Raised e) final).
  Proof.
    split.
    - intros ([[]|e] & H & ->); [by left|right; by exists e].
    - intros [[-> H]|(e & -> & H)]; [by exists (Returned tt)|by exists (Raised e)].
  Qed.

  Fixpoint copies (chunks : list text) : list task :=
    match chunks with [] => [] | chunk :: more => put None chunk :: copies more end.

  Lemma copied chunks prefix w content mid :
    completed (copies chunks) prefix w content mid ->
    content = prefix ++ concat chunks.
  Proof.
    revert prefix w. induction chunks as [|chunk chunks IH]; intros prefix w H;
      inversion H; subst; first by rewrite app_nil_r.
    match goal with Hput : put _ _ _ _ _ _ |- _ =>
      apply known_write in Hput as [[[= ->] _]|(e & Hbad & _)] end; last done.
    rewrite /= app_assoc. by eapply IH.
  Qed.
End Writer.
