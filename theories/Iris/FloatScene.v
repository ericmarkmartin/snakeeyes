From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects GraphEdit Text Floating
  DoubleText FloatInput FloatText BufferExports BufferScene FloatScene FloatService.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership Realization
  GraphTransition GraphEdit GraphAnswer GraphExport FloatInput.

Section Scratch.
  Context `{!ghost_varG Σ nat}.
  Variable runtime : scene -> option nat -> iProp Σ.

  (* A fresh exclusive ticket certifies the size including the NUL.
     Reserving it and surrendering it do not change the scene. *)
  Definition block n (p : gname) : iProp Σ := ghost_var p 1 (n:nat).

  Definition reserve : binding Σ nat (api_result gname nat).
  Proof.
    refine {| run := λ n Φ, (∀ p, block n p -∗ Φ (Returned p))%I |}.
    iIntros (n Φ Ψ) "H Hk". iIntros (p) "Hp". by iApply "Hk"; iApply "H".
  Defined.

  Definition retire : binding Σ gname unit.
  Proof.
    refine {| run := λ p Φ, ((∃ n, block n p) ∗ Φ tt)%I |}.
    iIntros (p Φ Ψ) "[$ H] Hk". by iApply "Hk".
  Defined.

  Lemma exclusive n k p : block n p -∗ block k p -∗ False.
  Proof.
    iIntros "Hn Hk". iDestruct (ghost_var_valid_2 with "Hn Hk") as %[H _].
    iPureIntro. exact (Qp.not_add_le_l _ _ H).
  Qed.

  Lemma reserve_correct : ⊢ reserve_spec (reader gname) runtime block reserve.
  Proof.
    iIntros "!>" (n w) "Hw". iIntros (p) "Hp".
    iExists w. iFrame. iPureIntro. split; last done. by exists p.
  Qed.

  Lemma retire_correct : ⊢ retire_spec (reader gname) runtime block retire.
  Proof.
    iIntros "!>" (n p err w) "Hp Hw". iSplitL "Hp"; first by iExists n.
    iExists w. by iFrame.
  Qed.

  Lemma realize_reserve : realizable reserve.
  Proof.
    iIntros (n Φ) "H". iMod (ghost_var_alloc n) as (p) "Hp".
    iModIntro. iExists (Returned p). by iApply "H".
  Qed.

  Lemma realize_retire : realizable retire.
  Proof. iIntros (p Φ) "[_ H]". by iExists tt. Qed.
End Scratch.

Section Services.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat),
    !ghost_mapG Σ unit (export_view nat unit)}.
  Variable γ : object_names.
  Variable η κ : gname.
  Local Notation hold := (root γ).
  Local Notation current := (registered γ η κ heap table).
  Local Notation ignore := (λ _, @None nat).
  Local Notation q := (reader gname).

  Definition scan_step data w (_ : option nat) :=
    let r := read data w in (r.1,r.2,pending r.1.1).
  Definition scan := edit_step γ heap η scan_step ignore ignore.
  Definition render_step x w old :=
    let e := render_error (policy w) in (e,rendered x old w,Some e).
  Definition diagnose := edit_step γ heap η render_step ignore ignore.
  Definition box := graph_answer γ heap η box_value.

  Lemma scan_resources data w :
    let r := read data w in
    graph_edit (heap w) (heap r.2) /\ available (heap r.2) (pending r.1.1) /\
      table r.2 = table w.
  Proof.
    unfold read. destruct (FloatToken.value _ _ _).
    - split; [apply SameGraph|done].
    - split; first apply SameGraph. split; last done.
      apply constant_live. change (syntax_error ∈ constants). unfold constants. set_solver.
  Qed.

  Lemma scan_correct : ⊢ backend_spec q current scan.
  Proof.
    iIntros "!>" (data w) "[Hw Htable]".
    destruct (scan_resources data w) as (Hg & He & Ht).
    iApply (run_edit γ heap η scan_step ignore ignore data w None _ Hg He I with "Hw []");
      first done.
    iIntros "Hw _". iExists (read data w).2.
    iSplit; first (iPureIntro; apply read_known; unfold scan_step; by destruct (read data w) as [[? ?] ?]).
    unfold registered. rewrite Ht. by iFrame.
  Qed.

  Lemma diagnose_correct : ⊢ report_spec q current hold diagnose.
  Proof.
    iIntros "!>" (x old w) "Hx [Hw Htable]".
    iApply (run_edit γ heap η render_step ignore ignore x w old _ (rendered_graph x old w)
      with "Hw []"); [|done|done|].
    - apply constant_live. apply render_live.
    - iIntros "Hw _". iExists (rendered x old w).
      unfold registered. rewrite rendered_table. by iFrame.
  Qed.

  Lemma box_resources d w :
    let r := box_value d w in
    graph_edit (heap w) (heap r.2) /\ live (heap r.2) (result_id r.1) /\ table r.2 = table w.
  Proof.
    unfold box_value. destruct (boxable d).
    - split; first apply SameGraph. split; last done.
      apply constant_live. change (thirty_seven ∈ constants). unfold constants. set_solver.
    - split; first apply SameGraph. split; last done.
      apply constant_live. change (allocation_error ∈ constants). unfold constants. set_solver.
  Qed.

  Lemma box_correct : ⊢ box_spec q current hold box.
  Proof.
    iIntros "!>" (d w) "[Hw Htable]". destruct (box_resources d w) as (Hg & Hlive & Ht).
    iApply (run_answer γ heap η box_value d w _ Hg Hlive with "Hw").
    iIntros "Hw Hout". iExists (box_value d w).2.
    iSplit; first (iPureIntro; by apply box_known).
    unfold registered. rewrite Ht. by iFrame.
  Qed.
End Services.
