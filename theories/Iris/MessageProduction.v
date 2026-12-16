From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Bind Methods ObjectCall Adoption.
Require SnakeEyes.Iris.BuildCall.

(* An intermediate formatting result is a root local to the consumer.
   The consumer decides when that root is released. The format bytes,
   argument cursor and all pointee loans return on either exit. *)
Section Production.
  Context {Σ : gFunctors} {W O E F B X : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable format : F -> X -> iProp Σ.
  Variable source : B -> X -> iProp Σ.
  Variable loans : X -> iProp Σ.
  Variable message : X -> effect W O E.
  Local Notation result := (api_result O E).

  Definition inputs f b x := (format f x ∗ source b x ∗ loans x)%I.
  Definition spec (make : binding Σ (F * B) result) :=
    (□ ∀ f b x w, inputs f b x -∗ runtime w None -∗
      run_effect runtime make (f,b) (message x) w
        (λ out _, inputs f b x ∗ success_refs hold out))%I.
End Production.

Section Capture.
  Context {Σ : gFunctors} {W O E A H V : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Variable entry : binding Σ A V.

  Definition capture :=
    dispatch (λ a, invoke entry a (λ v, invoke (adopt runtime denotes owns) v finish)).

  (* A constructor, a stream lookup and a method call have different
     arguments but the same transfer of a successful result. *)
  Lemma run_capture a action w Q :
    run_effect runtime (owned_binding denotes owns entry) a action w Q -∗
    run_effect runtime capture a action w
      (λ out after, Q out after ∗ success_refs (held denotes owns) out).
  Proof.
    iIntros "H". iApply (run_wand entry with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href H]". iDestruct "H" as (after Hrun) "[Hin Hw]".
    iPoseProof (import_result runtime denotes owns v out after with "Href Hw") as "H".
    iApply (run_wand with "H"). iIntros (seen) "(-> & Hout & Hw)".
    iExists after. by iFrame.
  Qed.
End Capture.

Section Constructor.
  Context {Σ : gFunctors} {W O E F B X H V : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable format : F -> X -> iProp Σ.
  Variable source : B -> X -> iProp Σ.
  Variable loans : X -> iProp Σ.
  Variable message : X -> effect W O E.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Variable entry : binding Σ (F * B) V.

  (* Starting with a result convention and a public constructor
     contract suffices. The raw entry never takes a ghost object ID. *)
  Theorem from_public :
    BuildCall.spec runtime format source loans loans message (owned_binding denotes owns entry) -∗
    spec runtime (held denotes owns) format source loans message
      (capture runtime denotes owns entry).
  Proof.
    iIntros "#Hapi !>" (f b x w) "(Hf & Hb & Hin) Hw".
    iApply run_capture. by iApply ("Hapi" $! f b x w with "Hf Hb Hin Hw").
  Qed.
End Constructor.
