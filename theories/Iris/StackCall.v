From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text BuildPlan VariadicCalls StackCall.
From SnakeEyes.Iris Require Import Contract Effects ObjectCall Bind BuildCall Publication StackReserve.

(* Both calls preserve the receiver and name. On a preflight or
   reservation failure the caller also gets the original arguments
   back. The boolean is a logical witness, not a second return value. *)
Section Call.
  Context {Σ : gFunctors} {W Key Slot E T S F B A : Type} `{Countable Id}.
  Variable m : variadic_model W Id Key Slot E.
  Variable replace : E -> E -> W -> W -> Prop.
  Variable mem : stack_memory W E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : T -> Id -> iProp Σ.
  Variable name : S -> option text -> iProp Σ.
  Variable format : F -> A -> iProp Σ.
  Variable source : B -> A -> iProp Σ.
  Variable before after : A -> iProp Σ.
  Variable jobs : A -> list (effect W Id E).
  Local Notation result := (api_result Id E).
  Local Notation arg := (T * S * F * B)%type.
  Local Notation run_call x key p := (call m replace mem x key (jobs p)).

  Definition spec (entry : binding Σ arg result) :=
    (□ ∀ h s f v x key p w, receiver h x -∗ name s key -∗ format f p -∗ source v p -∗
      before p -∗ runtime w None -∗
      run entry (h,s,f,v) (λ out, ∃ used final,
        ⌜run_call x key p used w out final⌝ ∗
        receiver h x ∗ name s key ∗ format f p ∗ source v p ∗
        resources (before p) (after p) used ∗ runtime final (pending out)))%I.

  (* Given evidence about the target and argument storage, a caller
     can determine consumption even on a null result. *)
  Lemma run_known entry h s f v x key p w used (op : effect W Id E) :
    (forall u out final, run_call x key p u w out final ->
      u = used /\ op w out final) ->
    spec entry -∗ receiver h x -∗ name s key -∗ format f p -∗ source v p -∗
    before p -∗ runtime w None -∗
    run_effect runtime entry (h,s,f,v) op w (λ _ _,
      receiver h x ∗ name s key ∗ format f p ∗ source v p ∗ resources (before p) (after p) used).
  Proof.
    iIntros (Hknown) "#Hapi Hx Hs Hf Hv Hb Hw".
    iApply (run_wand with "(Hapi Hx Hs Hf Hv Hb Hw)"). iIntros (out) "H".
    iDestruct "H" as (u final Hrun) "(Hx & Hs & Hf & Hv & Hi & Hw)".
    destruct (Hknown _ _ _ Hrun) as [-> Hstep]. iExists final. by iFrame.
  Qed.

  Context {D V L : Type}.
  Variable hold : Id -> iProp Σ.
  Variable denotes : V -> option L -> Prop.
  Variable owns : L -> Id -> iProp Σ.
  Variable project : A -> D.
  Variable read : binding Σ (F * B) D.
  Variable worker : T -> S -> D -> program Σ result.
  Variable publish : binding Σ result V.

  Definition worker_spec :=
    (□ ∀ h s x key p, executes runtime hold (before p) (after p) (receiver h x ∗ name s key)
      (run_call x key p) (worker h s (project p)))%I.

  Definition route : binding Σ arg V :=
    dispatch (λ a, invoke read (a.1.2,a.2) (λ tree,
      invoke (worker a.1.1.1 a.1.1.2 tree) tt (λ out, invoke publish out finish))).

  Theorem link :
    read_spec format source project read -∗ worker_spec -∗
    publication_spec runtime hold denotes owns publish -∗ spec (owned_binding denotes owns route).
  Proof.
    iIntros "#Hread #Hwork #Hpub !>" (h s f v x key p w) "Hx Hs Hf Hv Hin Hw".
    iApply (run_wand read with "(Hread Hf Hv)"). iIntros (tree) "(-> & Hf & Hv)".
    iPoseProof ("Hwork" $! h s x key p w with "Hin [Hx Hs] Hw") as "H"; first by iFrame.
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (used final Hrun) "(Hret & [Hx Hs] & Hr & Hw)".
    iApply (run_wand with "(Hpub Hr Hw)"). iIntros (value) "[Hr Hw]".
    iExists out. iFrame "Hr". iExists used,final. by iFrame.
  Qed.
End Call.
