From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import DictWalk.
From SnakeEyes.Iris Require Import Contract Reference OptionalObject Realization DictWalk CursorState.

(* Logical counterpart of client_next_value. The final argument is the
   client's private temporary. It is read only on a successful call. *)
Section NextValue.
  Context {H O : Type} `{!ghost_varG Σ (cursor_cell O)}.
  Local Notation slot := (option gname).
  Local Notation load := (read (O:=O) inr).
  Variable next : binding Σ (H * slot * slot * slot) bool.
  Variable promote : binding Σ (option O) (option O).

  Definition next_value : binding Σ (H * slot * slot) (option O).
  Proof.
    refine {| run := λ a Φ, run next (a.1.1,a.1.2,None,a.2) (λ b, if b
      then run load a.2 (λ v, run promote v Φ)
      else Φ None) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand next with "H").
    iIntros ([]) "H"; last by iApply "Hk".
    iApply (run_wand load with "H"). iIntros (v) "H". by iApply (run_wand promote with "H Hk").
  Defined.

  Lemma realize_next_value : realizable next -> realizable promote -> realizable next_value.
  Proof.
    iIntros (Hnext Hpromote [[p pos] tmp] Φ) "H".
    iMod (Hnext (p,pos,None,tmp) _ with "H") as ([]) "H"; last by iExists None.
    iMod (realize_read (O:=O) inr tmp _ with "H") as (v) "H".
    by iApply Hpromote.
  Qed.

  Context {W E : Type}.
  Variable model : walk_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable owns : O -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Local Notation num := (number (O:=O)).
  Local Notation denote := (@eq (option O)).
  Local Notation strong := (optional_owned denote owns).

  Definition after_step pos tmp old i (step : option (Z * (O * O))) r : iProp Σ :=
    match step with
    | None => (num pos i ∗ handle tmp old ∗ strong None r)%I
    | Some (j,(_,v)) => (num pos j ∗ handle tmp (Some v) ∗ strong (Some v) r)%I
    end.

  Lemma run_next_value limit p pos tmp old x w err xs i :
    positions model w x = Some xs -> (Z.of_nat (length xs) <= limit)%Z ->
    walk_spec model runtime receiver limit num (output live) next -∗
    promote_spec runtime denote owns live (λ _ x, x) promote -∗
    receiver p x -∗ runtime w err -∗ num pos i -∗ handle tmp old -∗
    run next_value (p,pos,tmp) (λ r, receiver p x ∗ runtime w err ∗
      after_step pos tmp old i (dict_next xs i) r)%I.
  Proof.
    iIntros (Hxs Hlen) "#Hnext #Hpromote Hp Hw Hi Htmp".
    iPoseProof ("Hnext" $! p pos None tmp None (Some old) x w err xs i
      with "[//] [//] Hp Hw Hi [//] Htmp") as "H".
    iApply (run_wand next with "H"). iIntros (b) "(Hp & Hw & H)".
    destruct (dict_next xs i) as [[j [key v]]|].
    - iDestruct "H" as "(-> & Hj & _ & %Hv & Htmp)".
      iApply (read_at (O:=O) inr tmp (Some v) _ with "Htmp"). iIntros "Htmp".
      iPoseProof ("Hpromote" $! (Some v) (Some v) w err with "[] Hw") as "H"; first done.
      iApply (run_wand promote with "H"). iIntros (r) "[Hr Hw]". by iFrame.
    - iDestruct "H" as "(-> & Hi & _ & Htmp)". by iFrame.
  Qed.
End NextValue.
