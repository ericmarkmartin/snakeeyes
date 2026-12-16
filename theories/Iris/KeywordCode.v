From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text KeywordCode.
From SnakeEyes.Iris Require Import Contract Effects Realization RealizeEffects.

(* One call has already fixed the input tuple and dictionary. Reading
   a positional item and a successful dictionary lookup each provide
   one temporary reference. A duplicate check consumes no output. *)
Record services (Σ : gFunctors) (O E P : Type) := Services {
  pin : binding Σ O O;
  probe : binding Σ text (api_result (option O) E);
  store : binding Σ (P * O) unit;
  release : binding Σ O unit;
  signal : binding Σ diagnostic E
}.
Arguments Services {Σ O E P} _ _ _ _ _.
Arguments pin {Σ O E P} _.
Arguments probe {Σ O E P} _.
Arguments store {Σ O E P} _.
Arguments release {Σ O E P} _.
Arguments signal {Σ O E P} _.

Section Interpreter.
  Context {Σ : gFunctors} {O E P : Type}.
  Variable svc : services Σ O E P.
  Local Notation action := (binding Σ (list P) (api_result unit E)).
  Implicit Types (next : action) (why : diagnostic) (x : O) (key : text) (keep : bool).

  Definition fail why : action.
  Proof.
    refine {| run := λ ps Φ, run (signal svc) why (λ e, Φ (Raised e)) |}.
    iIntros (ps Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (e) "H". by iApply "Hk".
  Defined.

  Definition skip next : action.
  Proof.
    refine {| run := λ ps Φ, match ps with
      | [] => False%I
      | _::rest => run next rest Φ
      end |}.
    iIntros ([|p rest] Φ Ψ) "H Hk"; first by iDestruct "H" as "[]".
    by iApply (run_wand with "H Hk").
  Defined.

  Definition discard x next : action.
  Proof.
    refine {| run := λ ps Φ, run (release svc) x (λ _, run next ps Φ) |}.
    iIntros (ps Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (_) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Definition write x next : action.
  Proof.
    refine {| run := λ ps Φ, match ps with
      | [] => False%I
      | p::rest => run (store svc) (p,x) (λ _, run (discard x next) rest Φ)
      end |}.
    iIntros ([|p rest] Φ Ψ) "H Hk"; first by iDestruct "H" as "[]".
    iApply (run_wand with "H"). iIntros (_) "H". by iApply (run_wand with "H Hk").
  Defined.

  Definition load x next : action.
  Proof.
    refine {| run := λ ps Φ, run (pin svc) x (λ actual, run (write actual next) ps Φ) |}.
    iIntros (ps Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (actual) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Definition temporary (keep : bool) x next :=
    if keep then write x next else discard x next.

  Definition lookup key keep (miss hit : action) : action.
  Proof.
    refine {| run := λ ps Φ, run (probe svc) key (λ answer,
      match answer with
      | Raised e => Φ (Raised e)
      | Returned None => run miss ps Φ
      | Returned (Some x) => run (temporary keep x hit) ps Φ
      end) |}.
    iIntros (ps Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([[x|]|e]) "H";
      last by iApply "Hk".
    all: by iApply (run_wand with "H Hk").
  Defined.

  Fixpoint interpret (task : code O) : action :=
    match task with
    | Done => pure_binding (λ _,tt)
    | Error problem => fail problem
    | Positional x next => load x (interpret next)
    | Skip next => skip (interpret next)
    | Lookup key keep miss hit => lookup key keep (interpret miss) (interpret hit)
    end.

  Definition available :=
    realizable (pin svc) /\ realizable (probe svc) /\ realizable (store svc) /\
    realizable (release svc) /\ realizable (signal svc).

  Lemma realize_temp keep x next :
    available -> realizable next -> realizable (temporary keep x next).
  Proof.
    iIntros ((_ & _ & Hstore & Hdrop & _) Hnext ps Φ) "H".
    destruct keep; last first.
    - iMod (Hdrop x _ with "H") as (_) "H". by iApply Hnext.
    - destruct ps as [|p rest]; first by iDestruct "H" as "[]".
      iMod (Hstore (p,x) _ with "H") as (_) "H". iMod (Hdrop x _ with "H") as (_) "H".
      by iApply Hnext.
  Qed.

  Theorem realize_interpret task :
    available -> realizable (interpret task).
  Proof.
    intros Ha. pose proof Ha as (Hpin & Hlookup & Hstore & Hdrop & Hsignal).
    induction task as [|why|x rest IH|rest IH|key keep miss Hmiss hit Hhit];
      first apply realize_pure.
    - iIntros (ps Φ) "H". iMod (Hsignal why _ with "H") as (e) "H". by iExists (Raised e).
    - iIntros (ps Φ) "H". iMod (Hpin x _ with "H") as (actual) "H".
      iApply (realize_temp true actual _ Ha IH ps Φ with "H").
    - iIntros ([|p ps] Φ) "H"; first by iDestruct "H" as "[]". by iApply IH.
    - iIntros (ps Φ) "H". iMod (Hlookup key _ with "H") as ([[x|]|e]) "H".
      + iApply (realize_temp keep x _ Ha Hhit ps Φ with "H").
      + by iApply Hmiss.
      + by iExists (Raised e).
  Qed.
End Interpreter.
