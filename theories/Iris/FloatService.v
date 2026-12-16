From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects GraphEdit Text Floating
  DoubleText FloatInput FloatText BufferExports BufferScene BufferProxy FloatBuffer
  FloatScene FloatService.
From SnakeEyes.Iris Require Import Contract Effects Methods Ownership Publication Loan
  RootedOperation Realization RealizePublication GraphTransition GraphEdit GraphAnswer
  BufferExports GraphExport BufferRegistration FloatInput FloatBuffer FloatScene.
Require SnakeEyes.Iris.BufferCallbacks.

Section Parser.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * option nat), !ghost_varG Σ nat,
    !ghost_mapG Σ unit (export_view nat unit)}.
  Variable γ : object_names.
  Variable η κ : gname.
  Local Notation q := (reader gname).
  Local Notation hold := (root γ).
  Local Notation current := (registered γ η κ heap table).
  Local Notation local := (identity_binding (Σ:=Σ) (A:=unit)).
  Local Notation drop := (BufferCallbacks.drop γ η).
  Local Notation receiver := (exports gname).

  Definition worker := bytes_entry (scan γ η) (box γ η)
    (diagnose γ η) reserve retire.

  Lemma worker_correct : ⊢ bytes_spec q current hold worker.
  Proof.
    iApply (implement_bytes q current hold block (scan γ η) (box γ η)
      (diagnose γ η) reserve retire).
    - iApply scan_correct.
    - iApply box_correct.
    - iApply diagnose_correct.
    - iApply reserve_correct.
    - iApply retire_correct.
  Qed.

  Lemma worker_realizable : realizable worker.
  Proof.
    apply realize_bytes.
    - apply realize_edit.
    - apply realize_answer.
    - apply realize_edit.
    - apply realize_reserve.
    - apply realize_retire.
  Qed.

  Theorem execute_worker x data w :
    let r := reply x data w in
    hold x -∗ current w None ==∗
      hold x ∗ success_refs hold r.1 ∗ current r.2 (pending r.1).
  Proof.
    iIntros (r) "Hx Hw". iPoseProof worker_correct as "#Hworker".
    iPoseProof ("Hworker" $! (x,data) with "Hx Hw") as "H".
    iMod (worker_realizable (x,data) _ with "H") as (out after Hstep) "[[Hx Hy] Hw]".
    apply (worker_known η x data w) in Hstep as [-> ->]. by iFrame.
  Qed.

  Corollary parse_separated w :
    hold source -∗ current w None ==∗
      hold source ∗ hold thirty_seven ∗ current (emit w Built) None.
  Proof. exact (execute_worker source [48;95;51;55]%Z w). Qed.

  Corollary malformed_mark w :
    hold source -∗ current w None ==∗
      hold source ∗ current (rendered source None w) (Some (render_error (policy w))).
  Proof.
    iIntros "Hx Hw". iMod (execute_worker source [48;95]%Z w with "Hx Hw") as "[$ [_ $]]".
    done.
  Qed.

  Definition entry := export_entry receiver current tt local local
    (request γ η κ) (notify γ η κ) (refuse γ η) (make γ η) drop worker.

  (* The same registration, copy and close services used by the
     integer example support a different worker and cleanup order. *)
  Theorem entry_correct :
    ⊢ rooted_operation current hold (read_float (model gname)) entry.
  Proof.
    iApply (implement_export receiver current hold simple_flag local_cell local_cell
      (fields canonical) (export_ticket γ κ) tt local local
      (request γ η κ) (notify γ η κ) (refuse γ η) (make γ η) drop worker
      eq_refl with "[] [] []").
    - by iIntros (p) "$".
    - iApply services_ready.
    - iApply BufferCallbacks.release_correct.
    - iApply worker_correct.
  Qed.

  Theorem entry_realizable : realizable entry.
  Proof.
    apply realize_export; try apply realize_identity.
    - apply realize_request.
    - apply realize_notify.
    - apply realize_edit.
    - apply realize_answer.
    - apply realize_edit.
    - apply worker_realizable.
  Qed.
End Parser.
