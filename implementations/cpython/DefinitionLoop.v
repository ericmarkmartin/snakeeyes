From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import TypeInfo.
From SnakeEyes.CAPI Require Import Reference Ssize Stack.
From SnakeEyes.CPython Require Import Probe TruthOps TruthDispatch DefinitionFrame DefinitionStep.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Loop.
  Context `{!refinedcG Σ}.

  Lemma wps_search_result env f p mro iv nv i n Φ :
    loop_layout f -> val_to_Z iv ssize_t = Some i -> val_to_Z nv ssize_t = Some n ->
    find_res f ↦ val_of_loc p -∗ find_mro f ↦ val_of_loc mro -∗
    find_i f ↦ iv -∗ find_n f ↦ nv -∗ search_temps f -∗
    (search_space f -∗ Φ (val_of_loc p)) -∗
    WPs Goto "#4" {{ search_blocks env f, Φ }}.
  Proof.
    iIntros (Hl Hi Hn) "Hr Ho Hi Hn Htemps Hnext".
    search_jump. wps_bind. iApply (wp_ptr_local _ _ _ (find_res_layout _ Hl) with "Hr").
    iIntros "Hr". iApply wps_return. iApply "Hnext". iFrame "Htemps".
    iSplitL "Hr"; first by iApply (forget_pointer _ _ (find_res_layout _ Hl) with "Hr").
    iSplitL "Ho"; first by iApply (forget_pointer _ _ (find_mro_layout _ Hl) with "Ho").
    iSplitL "Hi"; first by iApply (forget_int _ _ _ _ (find_i_layout _ Hl) Hi with "Hi").
    by iApply (forget_int _ _ _ _ (find_n_layout _ Hl) Hn with "Hn").
  Qed.

  Lemma wps_search_condition env f iv nv i n Φ :
    loop_layout f -> val_to_Z iv ssize_t = Some i -> val_to_Z nv ssize_t = Some n ->
    find_i f ↦ iv -∗ find_n f ↦ nv -∗
    (find_i f ↦ iv -∗ find_n f ↦ nv -∗
      WPs Goto (if bool_decide (i < n) then "#3" else "#4") {{ search_blocks env f, Φ }}) -∗
    WPs Goto "#2" {{ search_blocks env f, Φ }}.
  Proof.
    iIntros (Hl Hi Hn) "Hi Hn Hnext". search_jump. wps_bind.
    wp_bind. iApply (wp_int_local _ _ _ _ _ (find_i_layout _ Hl) Hi with "Hi"). iIntros "Hi".
    wp_bind. iApply (wp_int_local _ _ _ _ _ (find_n_layout _ Hl) Hn with "Hn"). iIntros "Hn".
    iApply (wp_order _ _ _ i n false); [done|done|]. iNext.
    iApply wps_if; first apply i2v_bool_Some.
    destruct (bool_decide (i < n)); by iApply ("Hnext" with "Hi Hn").
  Qed.

  Context {W O E : Type}.
  Variable model : type_model W O loc E.
  Variable w : W.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable def : loc.
  Variable R : iProp Σ.

  Fixpoint search_nodes mro i (order : list O) : iProp Σ :=
    match order with
    | [] => emp
    | cls :: tail => search_node model w live address def R mro i cls ∗
                     search_nodes mro (i + 1) tail
    end%I.

  (* Only a miss advances i. The returned module is the first match in
     the remaining MRO. On either exit, all inspected fields are restored. *)
  Lemma wps_search_loop env f mro iv nv i n order Φ :
    loop_layout f -> val_to_Z iv ssize_t = Some i -> val_to_Z nv ssize_t = Some n ->
    n = i + Z.of_nat (length order) ->
    search_helpers env -∗ valid_pointer R def -∗ R -∗ search_nodes mro i order -∗
    find_def_arg f ↦ val_of_loc def -∗ find_mro f ↦ val_of_loc mro -∗
    find_i f ↦ iv -∗ find_n f ↦ nv -∗ find_res f ↦ val_of_loc NULL_loc -∗ search_temps f -∗
    (∀ p, definition_result w live address p (first_match model w def order) -∗
      R -∗ search_nodes mro i order -∗ find_def_arg f ↦ val_of_loc def -∗ search_space f -∗
      Φ (val_of_loc p)) -∗
    WPs Goto "#2" {{ search_blocks env f, Φ }}.
  Proof.
    revert iv i. induction order as [|cls order IH].
    all: iIntros (iv i Hl Hi Hn Hlen) "#Hhelpers #Hdef HR Hnodes Hb Ho Hi Hn Hr Htemps Hnext";
      iApply (wps_search_condition _ _ _ _ _ _ _ Hl Hi Hn with "Hi Hn"); iIntros "Hi Hn".
    - rewrite bool_decide_false; last by simpl in Hlen; lia.
      iApply (wps_search_result _ _ _ _ _ _ _ _ _ Hl Hi Hn with "Hr Ho Hi Hn Htemps").
      iIntros "Hspace". iApply ("Hnext" with "[] HR Hnodes Hb Hspace"). iApply no_definition.
    - rewrite length_cons Nat2Z.inj_succ in Hlen. have Hlt : i < n by lia.
      rewrite bool_decide_true; last done.
      iDestruct "Hnodes" as "[Hnode Htail]".
      iApply (wps_search_step model w live address def R _ _ _ _ _ cls _ Hl Hi
        with "Hhelpers Hdef HR Hnode Hb Ho Hi Hr Htemps").
      iIntros (p) "Hfound HR Hnode Hb Ho Hi Hr Htemps". cbn [first_match].
      destruct (matches model w def cls) as [x|] eqn:Hmatch.
      + iApply (wps_search_result _ _ _ _ _ _ _ _ _ Hl Hi Hn with "Hr Ho Hi Hn Htemps").
        iIntros "Hspace". by iApply ("Hnext" with "Hfound HR [$Hnode $Htail] Hb Hspace").
      + iDestruct "Hfound" as "[%Hp _]". rewrite /borrowed val_to_of_loc in Hp. injection Hp as ->.
        search_jump.
        iApply (wps_increment _ _ _ _ _ _ _ (find_i_layout _ Hl) Hi Hlt
          (val_to_Z_in_range _ _ _ Hn) with "Hi").
        iIntros (next Hinc) "Hi".
        iApply (IH next (i + 1) Hl Hinc Hn with "Hhelpers Hdef HR Htail Hb Ho Hi Hn Hr Htemps").
        { lia. }
        iIntros (q) "Hfound HR Htail Hb Hspace".
        by iApply ("Hnext" with "Hfound HR [$Hnode $Htail] Hb Hspace").
  Qed.
End Loop.
