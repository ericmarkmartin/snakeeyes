From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text ParseUnits KeywordCode.
From SnakeEyes.Iris Require Import Contract Realization ParseUnits.
Require SnakeEyes.Iris.UnitProgram.

(* A single parser call fixes the physical tuple and keyword dictionary.
   Logical identities O and temporary handles H may differ. The hidden
   conversion trace carries a cleanup bit for each successful unit. *)
Record services (Σ : gFunctors) (O H D Y E : Type) := Services {
  pin : binding Σ O H;
  probe : binding Σ text (api_result (option H) E);
  visit : binding Σ (D * H) (unit_result Y E);
  release : binding Σ H unit;
  signal : binding Σ diagnostic E;
  undo : binding Σ D unit
}.
Arguments Services {Σ O H D Y E} _ _ _ _ _ _.
Arguments pin {Σ O H D Y E} _.
Arguments probe {Σ O H D Y E} _.
Arguments visit {Σ O H D Y E} _.
Arguments release {Σ O H D Y E} _.
Arguments signal {Σ O H D Y E} _.
Arguments undo {Σ O H D Y E} _.

Definition transcript Y E := (list (progress Y) * api_result unit E)%type.
Definition quiet {Y E D} (ds : list D) (out : api_result unit E) : transcript Y E :=
  (repeat Skipped (length ds),out).
Definition prefix {Y E} (head : progress Y) (r : transcript Y E) : transcript Y E :=
  (head :: r.1,r.2).

Section Interpreter.
  Context {Σ : gFunctors} {O H D Y E : Type}.
  Variable svc : services Σ O H D Y E.
  Local Notation action := (binding Σ (list D) (transcript Y E)).
  Implicit Types (next : action) (why : diagnostic) (x : O) (h : H) (key : text).

  Definition success : action.
  Proof.
    refine {| run := λ ds Φ, Φ (quiet ds (Returned tt)) |}.
    iIntros (ds Φ Ψ) "H Hk". by iApply "Hk".
  Defined.

  Definition fail why : action.
  Proof.
    refine {| run := λ ds Φ, run (signal svc) why (λ e, Φ (quiet ds (Raised e))) |}.
    iIntros (ds Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (e) "H". by iApply "Hk".
  Defined.

  Definition skip next : action.
  Proof.
    refine {| run := λ ds Φ, match ds with
      | [] => False%I
      | _::rest => run next rest (λ r, Φ (prefix Skipped r))
      end |}.
    iIntros ([|d ds] Φ Ψ) "H Hk"; first by iDestruct "H" as "[]".
    iApply (run_wand with "H"). iIntros (r) "H". by iApply "Hk".
  Defined.

  Definition discard h next : action.
  Proof.
    refine {| run := λ ds Φ, run (release svc) h (λ _, run next ds Φ) |}.
    iIntros (ds Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (_) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  (* The callback in release sees any write made by visit, including a
     partial write on failure. The cleanup pass has not yet started. *)
  Definition convert h next : action.
  Proof.
    refine {| run := λ ds Φ, match ds with
      | [] => False%I
      | d::rest => run (visit svc) (d,h) (λ reply,
          run (release svc) h (λ _,
            match reply with
            | Returned (y,b) => run next rest (λ r, Φ (prefix (Wrote y b) r))
            | Raised (written,e) => Φ (prefix (FailedAt written) (quiet rest (Raised e)))
            end))
      end |}.
    iIntros ([|d ds] Φ Ψ) "H Hk"; first by iDestruct "H" as "[]".
    iApply (run_wand with "H"). iIntros (reply) "H".
    iApply (run_wand with "H"). iIntros (_) "H".
    destruct reply as [[y b]|[written e]]; last by iApply "Hk".
    iApply (run_wand with "H"). iIntros (r) "H". by iApply "Hk".
  Defined.

  Definition load x next : action.
  Proof.
    refine {| run := λ ds Φ, run (pin svc) x (λ h, run (convert h next) ds Φ) |}.
    iIntros (ds Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (h) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Definition temporary (keep : bool) h next :=
    if keep then convert h next else discard h next.

  Definition lookup key (keep : bool) (miss hit : action) : action.
  Proof.
    refine {| run := λ ds Φ, run (probe svc) key (λ answer,
      match answer with
      | Raised e => Φ (quiet ds (Raised e))
      | Returned None => run miss ds Φ
      | Returned (Some h) => run (temporary keep h hit) ds Φ
      end) |}.
    iIntros (ds Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([[h|]|e]) "H";
      last by iApply "Hk".
    all: by iApply (run_wand with "H Hk").
  Defined.

  Fixpoint interpret (task : code O) : action :=
    match task with
    | Done => success
    | Error why => fail why
    | Positional x rest => load x (interpret rest)
    | Skip rest => skip (interpret rest)
    | Lookup key keep miss hit => lookup key keep (interpret miss) (interpret hit)
    end.

  Definition execute (task : code O) : binding Σ (list D) (answer Y E).
  Proof.
    refine {| run := λ ds Φ, run (interpret task) ds (λ r,
      match r.2 with
      | Returned _ => Φ (finished r.1 r.2)
      | Raised _ => rollback (undo svc) ds r.1 (Φ (finished r.1 r.2))
      end) |}.
    iIntros (ds Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([steps [u|e]]) "H"; first by iApply "Hk".
    iApply (rollback_wand with "H"). iApply "Hk".
  Defined.

  Definition available :=
    realizable (pin svc) /\ realizable (probe svc) /\ realizable (visit svc) /\
    realizable (release svc) /\ realizable (signal svc) /\ realizable (undo svc).

  Lemma realize_temporary keep h next :
    available -> realizable next -> realizable (temporary keep h next).
  Proof.
    iIntros ((_ & _ & Hv & Hr & _) Hnext ds Φ) "H".
    destruct keep; last first.
    - iMod (Hr h _ with "H") as (_) "H". by iApply Hnext.
    - destruct ds as [|d ds]; first by iDestruct "H" as "[]".
      iMod (Hv (d,h) _ with "H") as (reply) "H". iMod (Hr h _ with "H") as (_) "H".
      destruct reply as [[y b]|[written e]].
      + iMod (Hnext ds _ with "H") as (r) "H". by iExists (prefix (Wrote y b) r).
      + by iExists (prefix (FailedAt written) (quiet ds (Raised e))).
  Qed.

  Theorem realize_interpret task : available -> realizable (interpret task).
  Proof.
    intros Ha. pose proof Ha as (Hp & Hget & _ & _ & Hsignal & _).
    induction task as [|why|x rest IH|rest IH|key keep miss Hmiss hit Hhit].
    - iIntros (ds Φ) "H". by iExists (quiet ds (Returned tt)).
    - iIntros (ds Φ) "H". iMod (Hsignal why _ with "H") as (e) "H".
      by iExists (quiet ds (Raised e)).
    - iIntros (ds Φ) "H". iMod (Hp x _ with "H") as (h) "H".
      iApply (realize_temporary true h _ Ha IH ds Φ with "H").
    - iIntros ([|d ds] Φ) "H"; first by iDestruct "H" as "[]".
      iMod (IH ds _ with "H") as (r) "H". by iExists (prefix Skipped r).
    - iIntros (ds Φ) "H". iMod (Hget key _ with "H") as ([[h|]|e]) "H".
      + iApply (realize_temporary keep h _ Ha Hhit ds Φ with "H").
      + by iApply Hmiss.
      + by iExists (quiet ds (Raised e)).
  Qed.

  Lemma realize_rollback ds (steps : list (progress Y)) (Q : iProp Σ) :
    realizable (undo svc) -> rollback (undo svc) ds steps Q ==∗ Q.
  Proof. exact (UnitProgram.realize_rollback (undo svc) ds steps Q). Qed.

  Theorem realize_execute task : available -> realizable (execute task).
  Proof.
    iIntros (Ha ds Φ) "H". iMod (realize_interpret task Ha ds _ with "H") as ([steps [u|e]]) "H".
    - by iExists (finished steps (Returned u)).
    - iExists (finished steps (Raised e)).
      destruct Ha as (_ & _ & _ & _ & _ & Hu). by iApply (realize_rollback ds steps).
  Qed.
End Interpreter.
