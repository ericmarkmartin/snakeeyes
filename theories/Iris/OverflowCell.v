From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Integral IndexedInteger OverflowCell.
From SnakeEyes.Iris Require Import Contract Effects Methods Publication LengthConversion LongOrder
  Realization OutputCell.
Require SnakeEyes.Iris.Integral.
Local Open Scope Z_scope.

Section Binding.
  Context {Σ : gFunctors} {O E L : Type}.
  Variable write : binding Σ (L * Z) unit.

  (* A successful in-range conversion must leave the existing cell
     intact, even when a callback changed it away from zero. *)
  Definition mark : binding Σ (L * Z) unit.
  Proof.
    refine {| run := λ args Φ, if direction args.2 =? 0 then Φ tt
      else run write (args.1,direction args.2) Φ |}.
    iIntros (args Φ Ψ) "H Hk". destruct (direction args.2 =? 0).
    - by iApply "Hk".
    - by iApply (run_wand with "H Hk").
  Defined.

  Variable read : binding Σ O (option Z).
  Variable acquire : binding Σ (O * L) (api_result (O * Z) E).
  Variable drop : binding Σ (O * L) unit.

  Definition convert_binding : binding Σ (O * L) (api_result Z E).
  Proof.
    refine {| run := λ args Φ,
      run write (args.2,0) (λ _, run read args.1 (λ payload,
        match payload with
        | Some n => run mark (args.2,n) (λ _, Φ (Returned n))
        | None => run acquire args (λ result,
            match result with
            | Raised e => Φ (Raised e)
            | Returned r => run mark (args.2,r.2) (λ _,
                run drop (r.1,args.2) (λ _, Φ (Returned r.2)))
            end)
        end)) |}.
    iIntros (args Φ Ψ) "H Hk". iApply (run_wand write with "H"). iIntros (_) "H".
    iApply (run_wand read with "H"). iIntros ([n|]) "H".
    - iApply (run_wand mark with "H"). iIntros (_) "H". by iApply "Hk".
    - iApply (run_wand acquire with "H"). iIntros ([r|e]) "H"; last by iApply "Hk".
      iApply (run_wand mark with "H"). iIntros (_) "H".
      iApply (run_wand drop with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_mark : realizable write -> realizable mark.
  Proof.
    iIntros (Hwrite args Φ) "H". rewrite /mark /=.
    destruct (direction args.2 =? 0); last by iApply Hwrite. by iExists tt.
  Qed.

  Lemma realize_convert :
    realizable write -> realizable read -> realizable acquire -> realizable drop ->
    realizable convert_binding.
  Proof.
    iIntros (Hwrite Hread Hacquire Hdrop args Φ) "H".
    iMod (Hwrite _ _ with "H") as (_) "H".
    iMod (Hread _ _ with "H") as ([n|]) "H".
    - iMod (realize_mark Hwrite _ _ with "H") as (_) "H". by iExists (Returned n).
    - iMod (Hacquire _ _ with "H") as ([r|e]) "H"; last by iExists (Raised e).
      iMod (realize_mark Hwrite _ _ with "H") as (_) "H".
      iMod (Hdrop _ _ with "H") as (_) "H". by iExists (Returned r.2).
  Qed.
End Binding.

Section Implementation.
  Context {Σ : gFunctors} {W O E L : Type}.
  Variable m : indexed_integer W O E.
  Variable access : cell_access W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable writable : L -> iProp Σ.
  Variable stored : L -> Z -> iProp Σ.
  Local Notation handle := (logical_handle hold).
  Local Notation ints := (base m).

  Definition cell_at slot (old : option Z) :=
    match old with None => writable slot | Some value => stored slot value end.

  Definition write_spec (write : binding Σ (L * Z) unit) : iProp Σ :=
    (□ ∀ slot old n, ⌜sign n⌝ -∗ cell_at slot old -∗
      run write (slot,n) (λ _, stored slot n))%I.

  Definition acquire_spec (acquire : binding Σ (O * L) (api_result (O * Z) E)) : iProp Σ :=
    (□ ∀ x slot w, hold x -∗ stored slot 0 -∗ runtime w None -∗
      run acquire (x,slot) (λ out, ∃ mid before,
        ⌜index m x w out mid ∧ on_index access x w out mid 0 before⌝ ∗
        hold x ∗ success_refs (hold_index hold) out ∗ stored slot before ∗
        runtime mid (pending_error out)))%I.

  Definition drop_spec (drop : binding Σ (O * L) unit) : iProp Σ :=
    (□ ∀ tmp slot w seen, hold tmp -∗ stored slot seen -∗ runtime w None -∗
      run drop (tmp,slot) (λ _, ∃ after flag,
        ⌜release m tmp None w after ∧ on_release access tmp w after seen flag⌝ ∗
        stored slot flag ∗ runtime after None))%I.

  Lemma run_mark write slot n before :
    write_spec write -∗ stored slot before -∗
    run (mark write) (slot,n) (λ _, stored slot (prepared n before)).
  Proof.
    iIntros "#Hwrite Hs". rewrite /mark /prepared /=.
    destruct (direction n =? 0); first done.
    iApply ("Hwrite" $! slot (Some before) with "[] Hs"). iPureIntro. apply direction_sign.
  Qed.

  Theorem implement_convert write read acquire drop :
    write_spec write -∗ payload_spec m runtime hold read -∗
    acquire_spec acquire -∗ drop_spec drop -∗
    cell_spec runtime handle writable stored (convert m access)
      (convert_binding write read acquire drop).
  Proof.
    iIntros "#Hwrite #Hread #Hindex #Hdrop !>" (p slot x w) "[-> Hx] Hs Hw".
    iPoseProof ("Hwrite" $! slot None 0 with "[] Hs") as "Hinit"; first by iPureIntro; right; left.
    iApply (run_wand write with "Hinit").
    iIntros (_) "Hs". iApply (run_wand read with "(Hread Hx Hw)").
    iIntros (payload) "(-> & Hx & Hw)".
    destruct (integer_payload ints w x) as [n|] eqn:Hx.
    - iPoseProof (run_mark write slot n 0 with "Hwrite Hs") as "Hmark".
      iApply (run_wand (mark write) with "Hmark"). iIntros (_) "Hs".
      rewrite prepared_zero. iExists (direction n), w. iFrame.
      iPureIntro. by rewrite /convert Hx.
    - iApply (run_wand acquire with "(Hindex Hx Hs Hw)").
      iIntros ([r|e]) "H"; iDestruct "H" as (mid before [Hi Hfirst]) "(Hx & Htmp & Hs & Hw)".
      + iPoseProof (run_mark write slot r.2 before with "Hwrite Hs") as "Hmark".
        iApply (run_wand (mark write) with "Hmark"). iIntros (_) "Hs".
        iApply (run_wand drop with "(Hdrop Htmp Hs Hw)"). iIntros (_) "H".
        iDestruct "H" as (after flag [Hd Hlast]) "[Hs Hw]".
        iExists flag, after. iFrame. iPureIntro.
        rewrite /convert Hx. split; last done. destruct r as [tmp n]. by exists tmp, mid, before.
      + iExists before, mid. iFrame. iPureIntro. by rewrite /convert Hx.
  Qed.
End Implementation.

Section Projection.
  Context {Σ : gFunctors} {W O E H L : Type}.
  Variable m : indexed_integer W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable writable : L -> iProp Σ.
  Variable stored : L -> Z -> iProp Σ.
  Local Notation get := (extract (indexed_model m) CheckedSigned).
  Local Notation hide := (hide_cell writable stored (@expected E)).

  Lemma run_safe_output access entry p x w :
    safe_output m access x w ->
    cell_spec runtime receiver writable stored (convert m access) entry -∗
    receiver p x -∗ runtime w None -∗ run (hide entry) p (unary_post runtime receiver get p x w).
  Proof.
    intros Hsafe. apply run_projection. intros out flag after Hstep.
    split; first exact (forget_cell m access x w out flag after Hstep).
    exact (proj1 (safe_iff m access x w) Hsafe out flag after Hstep).
  Qed.

  Theorem isolated_equiv entry :
    cell_spec runtime receiver writable stored (convert m isolated) entry ⊣⊢
    Iris.Integral.overflow_spec (indexed_model m) runtime receiver (hide entry).
  Proof. apply cell_projection. apply isolated_exact. Qed.
End Projection.
