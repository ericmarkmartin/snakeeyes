From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ImportLevel ImportBytes.
From SnakeEyes.Iris Require Import Contract ImportLevel Argument Precondition.

Section Client.
  Context {Σ : gFunctors} {W O P E H V Input : Type}.
  Variable m : importer W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : Input -> text -> iProp Σ.
  Local Notation request := (λ input,import_bytes m input None None None 0).

  Definition direct_bytes_spec := unary_when runtime bytes (direct_input m) request.

  Lemma restrict_bytes entry :
    unary_spec runtime bytes (direct_bytes m) entry -∗ direct_bytes_spec entry.
  Proof.
    apply restrict_unary. intros input w r t Hplain.
    by apply (bytes_exact _ _ _ _ _ Hplain).
  Qed.

  (* A full object-level implementation with a C-string decoder is
     also sufficient. The other three input loans can each be NULL. *)
  Lemma restrict_general optional (number : V -> Z -> Prop) entry (null : H) (zero : V) :
    number zero 0%Z ->
    ImportLevel.bytes_spec m runtime optional number bytes entry -∗
    □ optional null None -∗
    direct_bytes_spec (reindex_binding entry (λ p,(p,null,null,null,zero))).
  Proof.
    intros Hz. iIntros "#Hapi #Hnull !>" (p input w _) "Hp Hw".
    iPoseProof ("Hapi" $! p null null null zero input None None None 0%Z w
      with "[//] Hp Hnull Hnull Hnull Hw") as "H".
    iApply (run_wand entry with "H"). iIntros (r) "H".
    iDestruct "H" as (t Hstep) "[[Hp _] Hw]". iExists t. by iFrame.
  Qed.
End Client.
