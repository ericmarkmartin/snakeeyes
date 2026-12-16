From iris.program_logic Require Import adequacy.
From caesium Require Import notation.
From SnakeEyes.CAPI Require Import NativeMachine NativeClosed.

(* A caller may consult a different slot after reentry. Compiled
   code and external import addresses are still the same. *)
Lemma instruction_table e σ q τ :
  c_step e σ q τ -> τ.(st_fntbl) = σ.(st_fntbl).
Proof.
  intros [K e' q' _ _ H].
  destruct H as [a s o b t fs H | a rf s o b t fs H | s];
    [destruct H | destruct H | ]; done.
Qed.

Lemma execution_table (a b : language.cfg c_lang) :
  rtc language.erased_step a b -> b.2.(st_fntbl) = a.2.(st_fntbl).
Proof.
  induction 1 as [|x y z [κ Hstep] _ IH]; first done.
  rewrite IH. destruct Hstep as [e σ q τ forks left right -> -> H].
  destruct (native_sequential _ _ _ _ _ _ H) as [-> ->]. by eapply instruction_table.
Qed.

Theorem adequate_table e σ φ :
  adequate (Λ:=c_lang) NotStuck e σ φ ->
  adequate (Λ:=c_lang) NotStuck e σ (λ v τ, τ.(st_fntbl) = σ.(st_fntbl) ∧ φ v τ).
Proof.
  intros [Hpost Hsafe]. constructor; last done. intros rest τ v Hrun.
  split; [exact (execution_table _ _ Hrun)|by eapply Hpost].
Qed.
