From Stdlib Require Import List ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects BuildValue BuildDrain BuildCollect.

(* do_mkstack calls do_mkvalue once per top-level unit. On failure,
   do_ignore processes the unread suffix before the stack releases its
   filled prefix in increasing index order. *)
Section Stack.
  Context {W O E : Type}.
  Variable m : build_model W O E.
  Variable replace : E -> E -> W -> W -> Prop.
  Local Notation task := (effect W O E).
  Variable apply_to : list O -> task.

  Definition append (xs : list O) x (w : W) ys after :=
    ys = xs ++ [x] /\ after = w.
  Definition build := collect m replace append (dispose m) apply_to.
  Definition stack jobs := build jobs [].

  Fixpoint converted (jobs : list task) w xs after : Prop :=
    match jobs with
    | [] => xs = [] /\ after = w
    | job :: more =>
        exists x mid tail, xs = x :: tail /\ job w (Returned x) mid /\
          converted more mid tail after
    end.

  Lemma converted_length jobs w xs after :
    converted jobs w xs after -> length xs = length jobs.
  Proof.
    revert w xs. induction jobs as [|job jobs IH]; intros w xs.
    - by intros [-> _].
    - intros (x & mid & tail & -> & _ & H). by rewrite /= (IH _ _ H).
  Qed.

  Definition failed (jobs : list task) prefix w (out : api_result O E) after :=
    exists earlier job later xs ready original mid e cleaned,
      jobs = earlier ++ job :: later /\ converted earlier w xs ready /\
      job ready (Raised original) mid /\ discard m replace later original mid e cleaned /\
      out = Raised e /\ dispose m (prefix ++ xs) e cleaned after.

  Lemma paths jobs prefix w out after :
    build jobs prefix w out after <->
    (exists xs ready, converted jobs w xs ready /\ apply_to (prefix ++ xs) ready out after) \/
    failed jobs prefix w out after.
  Proof.
    revert prefix w. induction jobs as [|job more IH]; intros prefix w; split.
    - intros H. left. exists [],w. by rewrite app_nil_r.
    - intros [(xs & ready & [-> ->] & H)|(earlier & j & later & xs & rest & H)].
      + by rewrite app_nil_r in H.
      + destruct H as (original & mid & e & cleaned & Heq & _). by destruct earlier.
    - intros ([x|err] & mid & Hj & H).
      + destruct H as (next & written & [-> ->] & H).
        apply IH in H as [(xs & ready & Hc & Hd)|
          (earlier & j & later & xs & ready & orig & last & e & cleaned & Heq & Hc & Hbad & Hdr & Hend & Hdrop)].
        * left. exists (x::xs),ready. rewrite -app_assoc in Hd. split; last done.
          by exists x,mid,xs.
        * right. exists (job::earlier),j,later,(x::xs),ready,orig,last,e,cleaned.
          rewrite -app_assoc in Hdrop. split; first by rewrite Heq.
          split; last done. by exists x,mid,xs.
      + destruct H as (e & cleaned & -> & Hd & Hp).
        right. exists [],job,more,[],w,err,mid,e,cleaned. by rewrite app_nil_r.
    - intros [(xs & ready & (x & mid & tail & -> & Hj & Hc) & Hd)|
        ([|f earlier] & j & later & xs & ready & orig & mid & e & cleaned & Heq & Hc & Hbad & Hdr & Hend & Hdrop)].
      + exists (Returned x),mid. split; first done. exists (prefix ++ [x]),mid.
        split; first done. apply IH. left. exists tail,ready. by rewrite -app_assoc.
      + injection Heq as <- <-. destruct Hc as [-> ->]. rewrite app_nil_r in Hdrop.
        exists (Raised orig),mid. split; first done. by exists e,cleaned.
      + injection Heq as <- Heq. destruct Hc as (x & first & tail & -> & Hj & Hc).
        exists (Returned x),first. split; first done. exists (prefix ++ [x]),first.
        split; first done. apply IH. right. exists earlier,j,later,tail,ready,orig,mid,e,cleaned.
        by rewrite -app_assoc.
  Qed.

  Theorem called jobs w x after :
    stack jobs w (Returned x) after <->
    exists xs ready, converted jobs w xs ready /\ apply_to xs ready (Returned x) after.
  Proof.
    rewrite /stack paths /=. split; last by left.
    intros [H|(a & j & b & xs & r & orig & mid & e & last & _ & _ & _ & _ & H & _)]; done.
  Qed.

  Lemma values xs prefix w out after :
    build (transfers xs) prefix w out after <-> apply_to (prefix ++ xs) w out after.
  Proof.
    revert prefix. induction xs as [|x xs IH]; intros prefix; first by rewrite app_nil_r.
    split.
    - intros (got & mid & [-> ->] & next & written & [-> ->] & H).
      apply IH in H. by rewrite -app_assoc in H.
    - intros H. exists (Returned x),w. split; first done.
      exists (prefix ++ [x]),w. split; first done. apply IH. by rewrite -app_assoc.
  Qed.

  Theorem single job w out after :
    stack [job] w out after <->
    exists got mid, job w got mid /\
      match got with
      | Returned x => apply_to [x] mid out after
      | Raised original => exists e fault, out = Raised e /\
          scratch m 0 mid original fault after /\ e = active original fault
      end.
  Proof.
    split; intros ([x|err] & mid & Hj & H).
    - destruct H as (next & written & [-> ->] & H). by exists (Returned x),mid.
    - destruct H as (e & cleaned & -> & Hd & ->). apply empty in Hd as (fault & Hs & He).
      exists (Raised err),mid. split; first done. by exists e,fault.
    - exists (Returned x),mid. split; first done. by exists [x],mid.
    - destruct H as (e & fault & -> & Hs & He). exists (Raised err),mid. split; first done.
      exists e,after. split; first done. split; last done. apply empty. by exists fault.
  Qed.
End Stack.
