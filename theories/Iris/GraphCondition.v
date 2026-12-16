From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Length Condition
  Indexed SequenceStorage GraphCollection.
From SnakeEyes.Iris Require Import Contract Argument Ownership Methods Publication
  Realization RealizeEffects Construction Condition GraphHandles SequenceStorage
  GraphList GraphListAccess.

Section Condition.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_varG Σ (option Id), !ghost_varG Σ (queue_state Id)}.
  Variable cfg : collection_config Id.
  Variable γ : object_names.
  Variable η δ ζ : gname.
  Local Notation state := (queue_state Id).
  Local Notation active := (GraphList.runtime cfg γ η δ ζ).
  Local Notation hold := (root γ).
  Local Notation loan := (graph_handle γ).
  Local Notation denotes := (@eq (option Id)).
  Variable test : Id -> effect state bool Id.
  Variable ask : binding Σ Id (api_result bool Id).
  Local Notation truth_spec := (unary_spec active loan test ask).

  (* Promote the selected handle in the world returned by the test.
     Its loan protects the identity across both calls. *)
  Definition promote := reindex_binding (graph_pin γ) (@Some Id).

  Lemma realize_promote : realizable promote.
  Proof. apply realize_reindex, realize_pin. Qed.

  Lemma promote_contract :
    ⊢ retain_item_spec active denotes loan loan promote.
  Proof.
    iPoseProof (GraphListAccess.promote_contract cfg γ η δ ζ) as "#Hpin".
    iIntros "!>" (p x w err) "[-> Hx] Hw".
    iAssert ⌜live (heap w) x⌝%I as %Hx.
    { iDestruct "Hw" as (rs) "[(_ & _ & [Hs _] & _) _]".
      by iApply (sequence_root_live with "Hs Hx"). }
    iPoseProof ("Hpin" $! (Some x) (Some x) w err with "[] Hw") as "H"; first done.
    iApply (run_wand (graph_pin γ) with "H"). iIntros (v) "[Hr $]".
    iDestruct (reference_exact with "Hr") as "[-> Hr]".
    iSplit; first done. iSplitL "Hx"; by iFrame.
  Qed.

  Context {m : Z}.
  Variable size : Id -> effect state (length_value m) Id.
  Variable count : binding Σ Id (api_result (length_value m) Id).

  Lemma run_guard x w answer after :
    realizable ask -> realizable count ->
    effect_at (guarded test size x) w answer after ->
    truth_spec -∗ unary_spec active loan size count -∗ hold x -∗ active w None ==∗
    hold x ∗ active after (pending answer).
  Proof.
    iIntros (Htest Hsize Hdone) "Hask Hcount Hx Hw".
    iPoseProof (guard_spec active loan test size ask count with "Hask Hcount") as "#Hguard".
    iPoseProof ("Hguard" $! x x w with "[Hx] Hw") as "H"; first by iFrame.
    iMod (realize_guard ask count Htest Hsize x _ with "H") as (r mid Hstep) "[[_ Hx] Hw]".
    destruct (proj1 (Hdone _ _) Hstep) as [-> ->]. by iFrame.
  Qed.

  Variable second_on_true : bool.
  Local Notation result := (chosen second_on_true).

  Lemma run_operand frame x y w answer after :
    lends loan frame x x -> lends loan frame y y ->
    realizable ask -> effect_at (test x) w answer after ->
    truth_spec -∗ frame -∗ active w None ==∗
    frame ∗ success_refs hold (result x y answer) ∗ active after (pending answer).
  Proof.
    iIntros (Hleft Hright Htest Hdone) "Hask Hframe Hw".
    iPoseProof (select_known active loan denotes loan None test ask promote second_on_true
      frame x y x y w answer after Hleft Hright Hdone
      with "Hask [] Hframe Hw") as "H"; first iApply promote_contract.
    iMod (realize_select None ask promote second_on_true Htest realize_promote
      (x,y) _ with "H") as (v) "(H & $ & $)".
    destruct answer as [b|e]; last done. by iDestruct "H" as "(_ & _ & $)".
  Qed.

  Lemma pair x y w answer after :
    realizable ask -> effect_at (test x) w answer after ->
    truth_spec -∗ hold x -∗ hold y -∗ active w None ==∗
    hold x ∗ hold y ∗ success_refs hold (result x y answer) ∗ active after (pending answer).
  Proof.
    iIntros (Htest Hdone) "Hask Hx Hy Hw".
    iMod (run_operand (loan x x ∗ loan y y)%I x y w answer after
      (Condition.left loan _ _ _ _) (Condition.right loan _ _ _ _) Htest Hdone
      with "Hask [Hx Hy] Hw") as "([[_ Hx] [_ Hy]] & $ & $)"; first by iFrame.
    by iFrame.
  Qed.

  (* When both expressions denote the same handle, one argument root
     suffices. The selected occurrence still adds a fresh root. *)
  Lemma alias x w answer after :
    realizable ask -> effect_at (test x) w answer after ->
    truth_spec -∗ hold x -∗ active w None ==∗
    hold x ∗ success_refs hold (result x x answer) ∗ active after (pending answer).
  Proof.
    iIntros (Htest Hdone) "Hask Hx Hw".
    iMod (run_operand (loan x x) x x w answer after (Condition.same loan x x)
      (Condition.same loan x x) Htest Hdone with "Hask [Hx] Hw")
      as "([_ $] & $ & $)"; first by iFrame.
    done.
  Qed.
End Condition.
