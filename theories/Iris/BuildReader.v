From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Text BuildPlan BuildRead.
From SnakeEyes.Iris Require Import Contract Realization BuildCall.
Require SnakeEyes.Iris.ArgumentReader.

(* Read two loans, run the decoder, return both loans. A binding chooses
   how to expose the byte string and the sequence of typed arguments. *)
Section Reader.
  Context {Σ : gFunctors} {F B D : Type}.
  Variable format : F -> text -> iProp Σ.
  Variable supplied : B -> list D -> iProp Σ.

  Definition reader := ArgumentReader.reader format supplied (@decode D).

  Lemma realize_reader : realizable reader.
  Proof. apply ArgumentReader.realize_reader. Qed.

  Context {A : Type}.
  Variable spell : A -> text.
  Variable args : A -> list D.
  Variable legal : forall a, shape (spell a) (args a).

  Theorem decode_inputs (valid : text -> Prop) :
    ⊢ read_spec
      (λ f p, ⌜valid (render spell p)⌝ ∗ format f (render spell p))
      (λ v p, supplied v (flat_map args (leaves p)))
      (transform (project spell args)) reader.
  Proof.
    apply (ArgumentReader.read_inputs format supplied decode
      (λ p, valid (render spell p)) (render spell) (λ p, flat_map args (leaves p))).
    intros p _. by apply decode_plan.
  Qed.
End Reader.
