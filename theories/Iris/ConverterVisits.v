From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result ParseUnits PathConversion.
From SnakeEyes.Iris Require Import Contract Realization ParseUnits UnitProgram
  PathConversion ParseConverters.

Section Adapters.
  Context {Σ : gFunctors} {O E H C L S : Type}.
  Variable absent : H.
  Variable call : C -> binding Σ (H * L) response.
  Local Notation D := (C * L * S)%type.
  Hypothesis available : ∀ c, realizable (call c).

  Lemma realize_visit :
    realizable (visit_path (O:=O) (E:=E) (S:=S) call).
  Proof.
    iIntros ([[[c p] old] h] Φ) "H".
    iMod (available c (h,p) _ with "H") as (code) "H".
    iDestruct "H" as (r _) "H". by iExists (ParseConverters.register r).
  Qed.

  Lemma realize_cleanup : realizable (undo_path (S:=S) absent call).
  Proof.
    iIntros ([[c p] old] Φ) "H".
    iMod (available c (absent,p) _ with "H") as (_) "H". by iExists tt.
  Qed.

  Theorem realize_paths {F} (start : binding Σ (H * F * list D) (api_result (list H) E)) :
    realizable start -> realizable
      (tuple_binding (visit_path (O:=O) call) (undo_path absent call) start).
  Proof. exact (realize_tuple _ _ start realize_visit realize_cleanup). Qed.

  (* Tuple loans may include extra ownership for the lifetime of the
     parse. A converter touches only the receiver part. *)
  Context {W : Type}.
  Variable paths : path_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable recv : H -> O -> iProp Σ.
  Variable saved : L -> S -> iProp Σ.
  Variable strong : L -> O -> iProp Σ.
  Variable cleared : L -> iProp Σ.
  Variable extra : O -> iProp Σ.

  Lemma with_resources k entry :
    converter_spec paths runtime recv absent saved strong cleared k entry -∗
    converter_spec paths runtime (λ h x, (recv h x ∗ extra x)%I)
      absent saved strong cleared k entry.
  Proof.
    iIntros "[#Hapi #Hundo]". iSplit; last done.
    iIntros "!>" (h p old x w) "[Harg Hex] Hp Hw".
    iApply (run_wand with "(Hapi Harg Hp Hw)"). by iIntros (code) "[$ $]".
  Qed.
End Adapters.
