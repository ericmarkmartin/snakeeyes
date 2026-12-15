From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Text BuildPlan BuildRead.
From SnakeEyes.Iris Require Import Contract Realization BuildCall.

(* Read two loans, run the decoder, return both loans. A binding chooses
   how to expose the byte string and the sequence of typed arguments. *)
Section Reader.
  Context {Σ : gFunctors} {F B D : Type}.
  Variable format : F -> text -> iProp Σ.
  Variable supplied : B -> list D -> iProp Σ.

  Definition reader : binding Σ (F * B) (plan (text * list D)).
  Proof.
    refine {| run := λ a Φ, (∃ s ds t, format a.1 s ∗ supplied a.2 ds ∗
      ⌜decode s ds = Some t⌝ ∗ (format a.1 s -∗ supplied a.2 ds -∗ Φ t))%I |}.
    iIntros (a Φ Ψ) "H Hk". iDestruct "H" as (s ds t) "(Hf & Hv & He & H)".
    iExists s,ds,t. iFrame. iIntros "Hf Hv". by iApply ("Hk" with "(H Hf Hv)").
  Defined.

  Lemma realize_reader : realizable reader.
  Proof.
    iIntros (a Φ) "H". iDestruct "H" as (s ds t) "(Hf & Hv & _ & H)".
    iModIntro. iExists t. by iApply ("H" with "Hf Hv").
  Qed.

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
    iIntros "!>" (f v p) "[%Hok Hf] Hv".
    iExists (render spell p), (flat_map args (leaves p)), (transform (project spell args) p).
    iFrame. iSplit; first by iPureIntro; apply decode_plan.
    iIntros "Hf Hv". by iFrame.
  Qed.
End Reader.
