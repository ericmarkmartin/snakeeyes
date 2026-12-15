From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import DictWalk.
From SnakeEyes.Iris Require Import Contract Realization DictWalk CursorState.

(* Package an operation that returns a borrowed logical pair as a cursor
   update. No stack layout, concrete C pointer, or reference count appears
   in the argument to [select]. *)
Section Cursor.
  Context {O H : Type} `{!ghost_varG Σ (cursor_cell O)}.
  Local Notation slot := (option gname).
  Local Notation args := (H * slot * slot * slot)%type.
  Local Notation step := (option (Z * (O * O)))%type.
  Local Notation load := (read (O:=O) inl).
  Local Notation save := (store (O:=O)).
  Variable select : binding Σ (H * Z) step.

  Definition entry : binding Σ args bool.
  Proof.
    refine {| run := λ a Φ, run load a.1.1.2 (λ i, run select (a.1.1.1,i)
      (λ out, match out with
      | None => Φ false
      | Some (j,(k,v)) =>
          run save (a.1.1.2,inl j) (λ _,
          run save (a.1.2,inr (Some k)) (λ _,
          run save (a.2,inr (Some v)) (λ _, Φ true)))
      end)) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand load with "H").
    iIntros (i) "H". iApply (run_wand select with "H").
    iIntros ([[j [k v]]|]) "H"; last by iApply "Hk".
    do 3 (iApply (run_wand save with "H"); iIntros (_) "H"). by iApply "Hk".
  Defined.

  Lemma realize_entry : realizable select -> realizable entry.
  Proof.
    iIntros (Hselect [[ [p pos] k] v] Φ) "H".
    iMod (realize_read (O:=O) inl pos _ with "H") as (i) "H".
    iMod (Hselect (p,i) _ with "H") as ([[j [key item]]|]) "H"; last by iExists false.
    iMod (realize_store (O:=O) (pos,inl j) _ with "H") as (_) "H".
    iMod (realize_store (O:=O) (k,inr (Some key)) _ with "H") as (_) "H".
    iMod (realize_store (O:=O) (v,inr (Some item)) _ with "H") as (_) "H".
    by iExists true.
  Qed.

  Context {W E : Type}.
  Variable model : walk_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable live : W -> O -> Prop.

  Definition select_spec :=
    (□ ∀ p x w err xs i, ⌜positions model w x = Some xs⌝ -∗
      receiver p x -∗ runtime w err -∗
      run select (p,i) (λ r, ⌜r = dict_next xs i⌝ ∗ receiver p x ∗ runtime w err ∗
        ⌜match r with Some (_,(k,v)) => live w k ∧ live w v | None => True end⌝))%I.

  Lemma implement_cursor limit :
    select_spec -∗
    walk_spec model runtime receiver limit (number (O:=O)) (output live) entry.
  Proof.
    iIntros "#Hselect !>" (p pos k v k0 v0 obj w err xs i Hxs _) "Hp Hw Hi Hk Hv".
    iApply (read_at (O:=O) inl pos i _ with "Hi"). iIntros "Hi".
    iApply (run_wand select with "(Hselect [//] Hp Hw)").
    iIntros (r) "(-> & Hp & Hw & %Hlive)".
    rewrite /walk_post. destruct (dict_next xs i) as [[j [key item]]|]; last by iFrame.
    destruct Hlive as [Hkey Hitem].
    iApply (store_at (O:=O) pos _ (inl j) _ with "Hi"). iIntros "Hi".
    iApply (store_borrow live _ _ _ _ _ Hkey with "Hk"). iIntros "Hk".
    iApply (store_borrow live _ _ _ _ _ Hitem with "Hv"). iIntros "Hv". by iFrame.
  Qed.
End Cursor.
