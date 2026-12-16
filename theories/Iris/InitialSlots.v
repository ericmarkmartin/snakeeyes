From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ParseUnits KeywordEvaluate.
From SnakeEyes.Iris Require Import KeywordEvaluate.

(* Interpret a parser's disposition relative to the actual initial
   contents. A partial write followed by failure is still a write.
   A refusal without a write restores the old contents, as does a
   skipped argument. *)
Definition materialize {Y} (old result : cell_state Y) :=
  match result with
  | Unchanged | Refused => old
  | Stored y => Stored y
  | Disposed y => Disposed y
  end.

Section Initial.
  Context {Σ : gFunctors} {W O A Y E D : Type}.
  Variable m : engine W O A Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable held : W -> option E -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable eligible : O -> Prop.
  Variable permit : A -> O -> W -> Prop.
  Variable seed : A -> D -> cell_state Y.

  Definition initialized a d st := slot a d (materialize (seed a d) st).

  (* A converter can borrow the fresh slot and return a refusal
     receipt. Only converters that actually run require this exchange.
     Skips leave even a nontrivial initial resource intact. *)
  Definition prepare :=
    forall a d, slot a d (seed a d) ==∗
      slot a d Unchanged ∗ (slot a d Refused ==∗ slot a d (seed a d)).

  Lemma transfer :
    prepare -> updates m runtime held slot eligible permit ->
    updates m runtime held initialized eligible permit.
  Proof.
    intros Hprep (Hp & Hg & Hv & Hr & Hs & Hu).
    split; [|split; [|split; [|split; [|split]]]].
    - exact Hp.
    - exact Hg.
    - iIntros (a x d w Hok) "Hx Hd".
      iMod (Hprep a d with "Hd") as "[Hd Hrestore]".
      iMod (Hv a x d w Hok with "Hx Hd") as "[Hx Hd]".
      destruct (visit m a x w) as [[[y b]|[[y|] e]] mid]; iFrame "Hx".
      + done.
      + done.
      + by iApply "Hrestore".
    - exact Hr.
    - exact Hs.
    - exact Hu.
  Qed.
End Initial.
