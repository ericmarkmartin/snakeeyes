From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Modules ModuleDef ExtensionDef
  ModuleCreation ModuleExecution.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall Temporary ModuleCreation.

Section Execution.
  Context {Σ : gFunctors} {W O D Fn E H : Type}.
  Variable m : execution W O D Fn E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable declaration : D -> description Fn -> iProp Σ.
  Let cm := construction m.
  Let em := ext cm.
  Let declared d := declaration d (body em d).
  Let release := release_value (module_ops em).

  (* The module definition's mutable header is never consulted. *)
  Definition exec_spec (entry : binding Σ (H * D) (api_result unit E)) : iProp Σ :=
    (□ ∀ h d x w, ⌜admissible m w d x⌝ -∗ receiver h x -∗ declared d -∗ runtime w None -∗
      run_effect runtime entry (h,d) (execute m d x) w (λ _ _, receiver h x ∗ declared d))%I.

  Context {V U : Type}.
  Variable limit : Z.
  Variable header : W -> D -> iProp Σ.
  Variable owns : H -> O -> iProp Σ.
  Variable denotes : U -> option H -> Prop.
  Variable test : H -> iProp Σ.

  Definition load_post d p spec w (z : U) : iProp Σ :=
    (receiver p spec ∗ declared d ∗
      ∃ out after, ⌜load m limit d spec w out after⌝ ∗ header after d ∗
        owned_result runtime denotes owns out after z)%I.

  (* This binding keeps the exact reference on success and calls drop
     only when the status returned by exec signals failure. An initial
     creation failure has no reference to drop. *)
  Lemma run_load
      (transport : ∀ u v d, index (numbers em) u d = index (numbers em) v d ->
                             header u d ⊢ header v d)
      (integer : V -> Z -> Prop) (make : binding Σ (D * H * V) U)
      (exec : binding Σ (H * D) (api_result unit E)) (drop : binding Σ U unit)
      d p ver spec w :
    integer ver abi_version -> can_init (numbers em) limit d w -> safe_load m limit d spec w ->
    multi_spec cm limit runtime header declaration receiver integer
      (owned_binding denotes owns make) -∗
    exec_spec exec -∗ release_spec runtime denotes owns release drop -∗
    object_loan receiver owns test -∗ header w d -∗ declared d -∗ receiver p spec -∗
    runtime w None -∗
    run make (d,p,ver) (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ load_post d p spec w z) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗ run exec (h,d) (λ out,
        match out with
        | Returned _ => load_post d p spec w v
        | Raised _ => run drop v (λ _, ∀ z, ⌜denotes z None⌝ -∗ load_post d p spec w z)
        end)))%I.
  Proof.
    iIntros (Hv Hinit Hsafe) "Hmake #Hexec #Hdrop #Hloan Hbase Hdecl Hspec Hw".
    iPoseProof (run_multi_abi cm limit runtime header declaration receiver integer
      (owned_binding denotes owns make) d p ver spec w Hv Hinit
      with "Hmake Hbase Hdecl Hspec Hw") as "H".
    iApply (run_wand make with "H"). iIntros (v) "H".
    iDestruct "H" as ([x|e]) "[Href H]".
    - iDestruct "H" as (made Hmade) "[(Hbase & Hdecl & Hspec) Hw]".
      destruct (Hsafe x made Hmade) as [Hadmit Hstable].
      iDestruct "Href" as (h Hhandle) "Hown".
      iDestruct ("Hloan" with "Hown") as "(Htest & Hx & Hback)".
      iRight. iExists h. iFrame "Htest". iSplit; first done.
      iPoseProof ("Hexec" $! h d x made with "[//] Hx Hdecl Hw") as "H".
      iApply (run_wand exec with "H"). iIntros ([[]|e]) "H".
      + iDestruct "H" as (after Hexec) "[[Hx Hdecl] Hw]".
        have Hstart : start m d x made (Returned x) after by apply started.
        iDestruct (transport _ _ _ (Hstable _ _ Hstart) with "Hbase") as "Hbase".
        iDestruct ("Hback" with "Hx") as "Hown".
        rewrite /load_post. iFrame "Hspec Hdecl".
        iExists (Returned x), after. iFrame "Hbase".
        iSplit; first by iPureIntro; apply loaded; exists made.
        iFrame "Hw". iExists h. by iFrame.
      + iDestruct "H" as (failed Hexec) "[[Hx Hdecl] Hw]".
        iDestruct ("Hback" with "Hx") as "Hown".
        iPoseProof ("Hdrop" $! v (Some x) failed (Some e) with "[Hown] Hw") as "H".
        { iExists h. by iFrame. }
        iApply (run_wand drop with "H"). iIntros (ignored) "H".
        iDestruct "H" as (after Hrelease) "Hw".
        have Hstart : start m d x made (Raised e) after.
        { apply abandoned. by exists failed. }
        iDestruct (transport _ _ _ (Hstable _ _ Hstart) with "Hbase") as "Hbase".
        iIntros (z Hz). rewrite /load_post. iFrame "Hspec Hdecl".
        iExists (Raised e), after. iFrame "Hbase".
        iSplit; last by iFrame. iPureIntro. apply chain_raised. right. by exists x, made.
    - iDestruct "H" as (after Hmake) "[(Hbase & Hdecl & Hspec) Hw]".
      iLeft. iFrame "Href". iIntros (z Hz). rewrite /load_post. iFrame "Hspec Hdecl".
      iExists (Raised e), after. iFrame "Hbase".
      iSplit; last by iFrame. iPureIntro. by apply chain_raised; left.
  Qed.
End Execution.
