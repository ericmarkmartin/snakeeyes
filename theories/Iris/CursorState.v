From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Realization.

(* The concrete binding uses stack cells. At the logical interface a
   writable position and each active output use exclusive cells in the
   same namespace. A position cannot alias either output, even on a miss. *)
Definition cursor_cell (O : Type) := (Z + option O)%type.

Section Cells.
  Context {O : Type} `{!ghost_varG Σ (cursor_cell O)}.
  Local Notation address := (option gname).
  Local Notation content := (cursor_cell O).

  Definition cell (p : address) (v : content) : iProp Σ :=
    match p with Some l => ghost_var l 1 v | None => False%I end.

  Definition number p i := cell p (inl i).
  Definition handle p v := cell p (inr v).

  Lemma new_cell v : ⊢ |==> ∃ p, cell p v.
  Proof.
    iMod (ghost_var_alloc v) as (l) "Hv". iModIntro. by iExists (Some l).
  Qed.

  Lemma separate p q v u :
    cell p v -∗ cell q u -∗ ⌜p ≠ q⌝.
  Proof.
    destruct p as [p|]; last by iIntros "[]".
    destruct q as [q|]; last by iIntros "_ []".
    iIntros "Hp Hq". iIntros (Heq). inversion Heq; subst.
    iDestruct (ghost_var_valid_2 with "Hp Hq") as %[Hle _].
    iPureIntro. by apply Qp.not_add_le_l in Hle.
  Qed.

  Definition read {T} (inject : T -> content) : binding Σ address T.
  Proof.
    refine {| run := λ p Φ, (∃ v, cell p (inject v) ∗ (cell p (inject v) -∗ Φ v))%I |}.
    iIntros (p Φ Ψ) "H Hk". iDestruct "H" as (v) "[Hp H]".
    iExists v. iFrame. iIntros "Hp". by iApply "Hk"; iApply "H".
  Defined.

  Lemma realize_read {T} (inject : T -> content) : realizable (read inject).
  Proof.
    iIntros (p Φ) "H". iDestruct "H" as (v) "[Hp H]".
    iModIntro. iExists v. by iApply "H".
  Qed.

  Lemma read_at {T} (inject : T -> content) p v (Φ : T -> iProp Σ) :
    cell p (inject v) -∗ (cell p (inject v) -∗ Φ v) -∗ run (read inject) p Φ.
  Proof. iIntros "Hp Hk". iExists v. by iFrame. Qed.

  (* An absent output discards the write without opening any cell. *)
  Definition store : binding Σ (address * content) unit.
  Proof.
    refine {| run := λ a Φ, match a.1 with
      | None => Φ tt
      | Some _ => (∃ old, cell a.1 old ∗ (cell a.1 a.2 -∗ Φ tt))%I
      end |}.
    iIntros ([[p|] v] Φ Ψ) "H Hk"; last by iApply "Hk".
    iDestruct "H" as (old) "[Hp H]". iExists old. iFrame.
    iIntros "Hp". by iApply "Hk"; iApply "H".
  Defined.

  Lemma realize_store : realizable store.
  Proof.
    iIntros ([[p|] v] Φ) "H"; last by iExists tt.
    iDestruct "H" as (old) "[Hp H]".
    iMod (ghost_var_update v with "Hp") as "Hp". iModIntro.
    iExists tt. by iApply "H".
  Qed.

  Lemma store_at p old next (Φ : unit -> iProp Σ) :
    cell p old -∗ (cell p next -∗ Φ tt) -∗ run store (p,next) Φ.
  Proof.
    destruct p as [p|]; last by iIntros "[]".
    iIntros "Hp Hk". iExists old. by iFrame.
  Qed.

  Context {W : Type}.
  Variable live : W -> O -> Prop.

  (* None means omitted. Some None means a present slot whose previous
     contents were null or uninitialized. A present slot may also contain
     an arbitrary stale identity. Only a newly written result is live. *)
  Definition output (p : address) (old : option (option O)) w (item : option O) : iProp Σ :=
    match old with
    | None => ⌜p = None⌝%I
    | Some v =>
        match item with
        | None => handle p v
        | Some x => (⌜live w x⌝ ∗ handle p (Some x))%I
        end
    end.

  Lemma store_borrow p old w x (Φ : unit -> iProp Σ) :
    live w x -> output p old w None -∗ (output p old w (Some x) -∗ Φ tt) -∗
    run store (p,inr (Some x)) Φ.
  Proof.
    destruct old as [v|].
    - iIntros (Hx) "Hp Hk".
      iApply (store_at _ _ _ _ with "Hp"). iIntros "Hp". iApply "Hk". by iFrame.
    - iIntros (_) "-> Hk". by iApply "Hk".
  Qed.
End Cells.
