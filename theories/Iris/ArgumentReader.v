From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.Iris Require Import Contract Realization BuildCall.

(* Read two loans, run the decoder, return both loans. A binding chooses
   how to expose the byte string and the sequence of typed arguments. *)
Section Reader.
  Context {Σ : gFunctors} {F B D T : Type}.
  Variable format : F -> text -> iProp Σ.
  Variable supplied : B -> list D -> iProp Σ.

  Variable decode : text -> list D -> option T.

  Definition reader : binding Σ (F * B) T.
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

  Context {X : Type}.
  Variable valid : X -> Prop.
  Variable spelling : X -> text.
  Variable args : X -> list D.
  Variable erase : X -> T.

  Theorem read_inputs :
    (forall x, valid x -> decode (spelling x) (args x) = Some (erase x)) ->
    ⊢ read_spec
      (λ f x, ⌜valid x⌝ ∗ format f (spelling x))
      (λ v x, supplied v (args x)) erase reader.
  Proof.
    intros H. iIntros "!>" (f v x) "[%Hvalid Hf] Hv".
    iExists (spelling x), (args x), (erase x). iFrame.
    iSplit; first by iPureIntro; apply H.
    iIntros "Hf Hv". by iFrame.
  Qed.
End Reader.
