From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences Length.

Section Values.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation model := (sequence_model limit fault).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation state := (graph_runtime objects γ id aux).
  Local Notation length_of := (length_entry model δ).
  Local Notation check := (typed_regs model γ δ objects aux).
  Local Notation env := (environment Σ (sequence_state Id) Id).
  Local Notation result := (api_result (length_value limit) Id).
  Implicit Types (x : Id) (w : sequence_state Id) (header : sequence_header Id)
    (family : array_kind) (items : list Id) (Γ : env).
  Implicit Types (zs : list Z) (φ : outcome Id -> Prop) (P : Z -> Prop)
    (Q : postcondition Σ (sequence_state Id) Id).

  (* The storage profile reads its length without changing the world.
     The continuation can therefore keep this environment and refine
     the new register. The general TyBindLength rule also supports
     operations that must replace the environment. *)
  Lemma bind_refinement Γ zs i x next Q P (R : Id -> Prop) :
    names Γ !! i = Some x ->
    (∀ w, state w None -∗ evidence Γ w -∗
      ⌜match length_result (inspect_length limit fault w x) with
        | Returned n => P n | Raised e => R e end⌝) ->
    (∀ e w, R e -> evidence Γ w -∗ Q w (Raised e)) ->
    (∀ z, P z -> check Γ (z::zs) next Q) ->
    check Γ zs (BindLength i next) Q.
  Proof.
    intros Hi Hpre Hfail Hnext.
    eapply TyBindLength with (P := P) (D := λ _, Γ); [exact Hi| |done|exact Hnext].
    eapply typed_by_contract with (P := λ w,
      match length_result (inspect_length limit fault w x) with
      | Returned n => P n | Raised e => R e end);
      [apply length_contract|exact Hpre|].
    iIntros (w out after Hknown Hstep) "Htypes". apply size_exact in Hstep as [-> ->].
    destruct (inspect_length limit fault w x) as [n|e]; first by iFrame.
    by iApply (Hfail e w Hknown with "Htypes").
  Qed.

  Lemma bind_known x header family items k zs next Q n :
    (match k with StoredLength => length items | Override answer => answer end) = n ->
    (Z.of_nat n <= limit)%Z ->
    check (aliases γ η x header family items (Some k)) (Z.of_nat n :: zs) next Q ->
    check (aliases γ η x header family items (Some k)) zs (BindLength 1 next) Q.
  Proof.
    intros Hn Hbound Hnext.
    eapply bind_refinement with (x := x) (P := λ z, z = Z.of_nat n) (R := λ _, False); first done.
    - iIntros (w) "Hw Henv". iEval (rewrite alias_evidence) in "Henv".
      iDestruct "Henv" as "[Hpub %Hslot]".
      iDestruct (observe_sequence with "Hw Hpub") as %[Hvalid Hrow]. iPureIntro.
      rewrite (published_length limit fault w x header family items k Hvalid Hrow Hslot)
        Hn (checked_value limit fault n Hbound). done.
    - done.
    - by intros z ->.
  Qed.

  Lemma bind_unknown Γ zs i x next φ :
    names Γ !! i = Some x ->
    φ (Raised fault) ->
    (∀ z, (0 <= z <= limit)%Z -> check Γ (z::zs) next (observed φ)) ->
    check Γ zs (BindLength i next) (observed φ).
  Proof.
    intros Hi Hfault Hnext.
    eapply bind_refinement with (P := λ z, (0 <= z <= limit)%Z) (R := λ e, φ (Raised e));
      [exact Hi| |by iIntros (e w He) "_"|exact Hnext].
    iIntros (w) "_ _". iPureIntro.
    destruct (inspect_length limit fault w x) as [n|e] eqn:Hr.
    - split; [apply length_nonnegative|apply Ssize.ssize_range].
    - by rewrite (inspection_failure limit fault w x e Hr).
  Qed.
End Values.
