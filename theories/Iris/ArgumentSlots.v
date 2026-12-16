From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import ParseArgs ArgumentSlots.
From SnakeEyes.Iris Require Import Contract ParseArgs Realization CursorState.

Section Writes.
  Context {Σ : gFunctors} {O P V : Type}.
  Variable cell : P -> V -> iProp Σ.
  Variable encode : O -> V.
  Variable put : binding Σ (P * V) unit.

  Definition cells ps vs := ([∗ list] p;v ∈ ps;vs, cell p v)%I.

  (* A skipped output consumes a position without a store. An omitted
     tail stops the walk, preserving any remaining destination cells. *)
  Fixpoint walk (ps : list P) (changes : list (option O)) (Φ : unit -> iProp Σ) {struct changes} : iProp Σ :=
    match changes, ps with
    | [], _ => Φ tt
    | _ :: _, [] => False%I
    | Some obj :: rest, p :: tail => run put (p,encode obj) (λ _, walk tail rest Φ)
    | None :: rest, _ :: tail => walk tail rest Φ
    end.

  Definition write : binding Σ (list P * list (option O)) unit.
  Proof.
    refine {| run := λ a, walk a.1 a.2 |}.
    intros [ps changes] Φ Ψ. simpl. revert ps.
    induction changes as [|[x|] rest IH]; intros [|p ps]; simpl; iIntros "H Hk";
      try by iApply "Hk".
    - by iDestruct "H" as "[]".
    - iApply (run_wand with "H"). iIntros (_) "H". by iApply (IH with "H Hk").
    - by iDestruct "H" as "[]".
    - by iApply (IH with "H Hk").
  Defined.

  Lemma realize_write : realizable put -> realizable write.
  Proof.
    intros Hput [ps changes] Φ. simpl. revert ps.
    induction changes as [|[x|] rest IH]; intros ps; iIntros "H".
    - by iExists tt.
    - destruct ps as [|p ps]; first by iDestruct "H" as "[]".
      iMod (Hput (p,encode x) _ with "H") as (_) "H". by iApply IH.
    - destruct ps as [|p ps]; first by iDestruct "H" as "[]". by iApply IH.
  Qed.

  Definition can_store : iProp Σ :=
    (□ ∀ p old value, cell p old -∗ run put (p,value) (λ _, cell p value))%I.

  Lemma run_write ps old changes (Φ : unit -> iProp Σ) :
    length changes <= length ps ->
    can_store -∗ cells ps old -∗ (cells ps (patch encode old changes) -∗ Φ tt) -∗
    run write (ps,changes) Φ.
  Proof.
    revert ps old. induction changes as [|[x|] rest IH]; intros ps old Hlen.
    - iIntros "_ H Hk". by iApply "Hk".
    - destruct ps as [|p ps]; simpl in Hlen; first lia. destruct old as [|v vs]; first by iIntros "_ []".
      iIntros "#Hput [Hp Hps] Hk". iApply (run_wand with "(Hput Hp)"). iIntros (_) "Hp".
      iApply (IH ps vs with "Hput Hps"); first lia.
      iIntros "Hps". iApply "Hk". by iFrame.
    - destruct ps as [|p ps]; simpl in Hlen; first lia. destruct old as [|v vs]; first by iIntros "_ []".
      iIntros "#Hput [Hp Hps] Hk". iApply (IH ps vs with "Hput Hps");
        first lia.
      iIntros "Hps". iApply "Hk". by iFrame.
  Qed.

  Context {W : Type}.
  Definition storage (live : W -> O -> Prop) : output_ops Σ W O P V :=
    OutputOps cells (λ _, patch encode) live.
End Writes.

(* A logical output slot reuses the cursor-cell resource. A slot may
   start null or stale. Successful storage grants no object root. *)
Section Handles.
  Context {O : Type} `{!ghost_varG Σ (cursor_cell O)}.
  Local Notation address := (option gname).
  Local Notation word := (option O).

  Definition store_word : binding Σ (address * word) unit.
  Proof.
    refine {| run := λ a, run store (a.1,inr a.2) |}.
    iIntros (a Φ Ψ) "H Hk". by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_word : realizable store_word.
  Proof. intros [p v] Φ. apply (realize_store (p,inr v)). Qed.

  Lemma can_store_word : ⊢ can_store handle store_word.
  Proof.
    iIntros "!>" (p old value) "Hp".
    iApply (store_at p (inr old) (inr value) _ with "Hp"). by iIntros "$".
  Qed.
End Handles.
