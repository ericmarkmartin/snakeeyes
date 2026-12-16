From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Text ParseArgs GraphArguments.
From SnakeEyes.Iris Require Import Contract Ownership ParseArgs Realization CursorState GraphArguments.

(* VaParse consumes its local copy of the tail. The original cursor is
   still active after either success or failure. The program gets the
   output addresses by reading the cursor, never from the ghost list of
   positions passed to the specification. *)
Section Copy.
  Context {Σ : gFunctors} {H F A P O E : Type}.
  Variable snapshot : binding Σ A (list P).
  Variable direct : binding Σ (H * F * unit * list P) (report O E).

  Definition copied : binding Σ (H * F * A * list P) (report O E).
  Proof.
    refine {| run := λ a Φ, run snapshot a.1.2 (λ ps, run direct (a.1.1,tt,ps) Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (ps) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_copied : realizable snapshot -> realizable direct -> realizable copied.
  Proof.
    iIntros (Hread Hparse a Φ) "H". iMod (Hread a.1.2 _ with "H") as (ps) "H".
    by iApply Hparse.
  Qed.

  Context {W V : Type}.
  Variable m : parser W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable storage : output_ops Σ W O P V.
  Variable reference : H -> option O -> iProp Σ.
  Variable name : F -> text -> iProp Σ.
  Variable active : A -> list P -> iProp Σ.

  Lemma implement_copy n :
    (□ ∀ a ps, active a ps -∗ run snapshot a
      (λ actual, ⌜actual = ps⌝ ∗ active a ps)) -∗
    parse_spec m runtime storage reference name (λ _ _, emp) TupleInput n direct -∗
    parse_spec m runtime storage reference name active TupleInput n copied.
  Proof.
    iIntros "#Hcopy #Hparse !>" (x f a ps vs p bytes arg w Hvalid)
      "Hx Hf Hcursor Hs Hw".
    iApply (run_wand with "(Hcopy Hcursor)"). iIntros (actual) "[-> Hcursor]".
    iPoseProof ("Hparse" $! x f tt ps vs p bytes arg w with "[//] Hx Hf [] Hs Hw") as "H";
      first done.
    iApply (run_wand with "H"). iIntros (out) "($ & $ & _ & $)". done.
  Qed.
End Copy.

Section Implementation.
  Local Notation address := (option gname).
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id),
    !ghost_varG Σ (cursor_cell Id), !ghost_varG Σ (cursor_cell (list address))}.
  Variable γ : object_names.
  Variable η : gname.
  Variable system typ : Id.

  Definition active (c : address) (ps : list address) := handle c (Some ps).
  Definition snapshot := read (λ ps : list address, inr (Some ps)).
  Definition entry := copied snapshot (parse_entry γ η system typ TupleInput).

  Lemma entry_real : realizable entry.
  Proof. apply realize_copied; [apply realize_read|apply realize_parse]. Qed.

  Theorem entry_ok n :
    ⊢ parse_spec (arguments system typ) (argument_runtime γ η system typ)
      outputs (reference γ) label active TupleInput n entry.
  Proof.
    iApply (implement_copy snapshot (parse_entry γ η system typ TupleInput)
      (arguments system typ) (argument_runtime γ η system typ)
      outputs (reference γ) label active n with "[] []").
    - iIntros "!>" (a ps) "H". iApply (read_at _ a ps _ with "H"). by iIntros "$".
    - iApply parse_ok.
  Qed.
End Implementation.
