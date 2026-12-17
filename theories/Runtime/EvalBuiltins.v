From Stdlib Require Import ssreflect Setoid.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram FrameScopes Evaluation.

(* Builtins lookup can execute arbitrary equality callbacks. Project a
   module dictionary or the ambient builtins only in the resulting
   world. No object in this selection is an owned return. *)
Section Choice.
  Context {W O : Type}.
  Variable ambient : W -> O.
  Variable module_dict : W -> O -> option O.

  Definition choose (x : option O) w :=
    match x with Some obj => default obj (module_dict w obj) | None => ambient w end.

  Lemma module_choice x w d :
    module_dict w x = Some d -> choose (Some x) w = d.
  Proof. by intros H; rewrite /choose H. Qed.

  Lemma direct_choice x w :
    module_dict w x = None -> choose (Some x) w = x.
  Proof. by intros H; rewrite /choose H. Qed.

  Context {E : Type}.
  Variable find : O -> effect W (option O) E.
  Definition select g := chain (find g) (λ b w,succeed (choose b w) w).

  Lemma selected g w b t :
    select g w (Returned b) t ↔ ∃ x,find g w (Returned x) t ∧ choose x t = b.
  Proof.
    unfold select. rewrite chain_returned. split.
    - intros (x & u & Hfind & Heq & ->). exists x. split; [done|by injection Heq].
    - intros (x & Hfind & <-). by exists x,t.
  Qed.

  Lemma failed g w e t : select g w (Raised e) t ↔ find g w (Raised e) t.
  Proof.
    unfold select. rewrite chain_raised. split; last by left.
    by intros [H| (x & u & _ & H & _)]; last discriminate.
  Qed.
End Choice.

Definition current_builtins {W A O E} (ev : evaluator W A O E) w :=
  builtins (frames ev) w (current (frames ev) w).

Lemma resolve_exact {W A O E} (ev : evaluator W A O E) g :
  select (current_builtins ev) (module_dict ev) (find_builtins ev) g = resolve ev g.
Proof. reflexivity. Qed.

Record callbacks (S Id : Type) := {
  lookup : Id -> program S (option Id) Id;
  fallback : S -> Id;
  dictionary : S -> Id -> option Id
}.
Arguments lookup {S Id} _.
Arguments fallback {S Id} _.
Arguments dictionary {S Id} _.

Section Program.
  Context {S Id : Type}.
  Variable c : callbacks S Id.
  Local Notation result := (choose (fallback c) (dictionary c)).
  Definition run g := EffectProgram.bind (lookup c g) (λ b s,(Returned (result b s),s)).

  Theorem run_ok g :
    implements (select (fallback c) (dictionary c) (λ x,related (lookup c x)) g) (run g).
  Proof. apply bind_ok; first apply related_ok. by intros x s. Qed.

  Lemma on_success g s b t :
    lookup c g s = (Returned b,t) -> run g s = (Returned (result b t),t).
  Proof. intros H. by rewrite /run /EffectProgram.bind H. Qed.

  Lemma on_failure g s e t :
    lookup c g s = (Raised e,t) -> run g s = (Raised e,t).
  Proof. intros H. by rewrite /run /EffectProgram.bind H. Qed.
End Program.
