From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls Methods MethodComparison Exception.
From SnakeEyes.CAPI Require Import Stack Reference Exception.
From SnakeEyes.CPython Require Import Thread Fields MethodDispatch RichTables
  RichSlotModel RichSlotFrame.

Local Open Scope string_scope.

Definition rs_select env f :=
  (Call (Val (rs_lookup env))
    [@{expr} use{PtrOp} (Val (rs_self f));
      use{PtrOp} (rd_index void* (rs_names env) (rs_op f)); &(Val (rs_flag f))])%E.

Section Lookup.
  Context {W S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable methods : method_model W Id S E.
  Variable protocol : comparison_protocol W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable target_owned : loc -> method_target Id -> iProp Σ.
  Variable env : rich_slot_symbols.
  Variable identifier : comparison -> loc.

  Definition rs_names_access : iProp Σ :=
    (□ ∀ op w, runtime w None -∗
      rd_pointer_cell (rs_names env) op (identifier op) ∗
      (rd_pointer_cell (rs_names env) op (identifier op) -∗ runtime w None))%I.

  Definition rs_lookup_calls : iProp Σ :=
    (∀ op, method_lookup_spec methods (comparison_name op) runtime receiver target_owned
      (rs_lookup env) (identifier op))%I.

  Definition rs_target_live : iProp Σ :=
    (□ ∀ fn target w, target_owned fn target -∗ runtime w None -∗ loc_in_bounds fn 0)%I.

  Lemma wp_rs_lookup f p i x op w (Φ : val -> iProp Σ) :
    rs_layout f -> val_to_Z i i32 = Some (comparison_code op) ->
    rs_names_access -∗ rs_lookup_calls -∗
    rs_self f ↦ val_of_loc p -∗ rs_op f ↦ i -∗ rs_flag f ↦|it_layout i32| -∗
    receiver p x -∗ runtime w None -∗
    (∀ v, rs_self f ↦ val_of_loc p -∗ rs_op f ↦|it_layout i32| -∗
       method_lookup_post methods (comparison_name op) runtime receiver target_owned
         p x w (rs_flag f) v -∗ Φ v) -∗
    WP rs_select env f {{ Φ }}.
  Proof.
    iIntros ((Ha & _ & Hc & _) Hi) "#Hnames #Hlookup Ha Hc Hu Hp Hw Hnext".
    rewrite /rs_select. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iDestruct ("Hnames" $! op w with "Hw") as "[Hslot Hclose]".
    iPoseProof (read_rd_pointer _ _ _ _ _ Hc Hi) as "#Hread".
    iApply ("Hread" with "[$Hc $Hslot]"). iIntros "[Hc Hslot]".
    iPoseProof (forget_int _ _ _ _ Hc Hi with "Hc") as "Hc".
    iDestruct ("Hclose" with "Hslot") as "Hw". iApply @wp_value; first done.
    iApply (wp_wand with "(Hlookup Hp Hw Hu)"). iIntros (v) "Hpost".
    by iApply ("Hnext" with "Ha Hc Hpost").
  Qed.

  (* The pinned build returns the immortal singleton directly. The
     physical count need not change when a new logical root is issued. *)
  Definition rs_decline : iProp Σ :=
    (□ ∀ w, runtime w None ={⊤}=∗
      optional_ref owned (Some (declined_object protocol)) (val_of_loc (rs_declined env)) ∗
      runtime w None)%I.

  Lemma wps_rs_missing f x w err Φ :
    clear_spec runtime (clear_lookup_error protocol) (rs_clear env) -∗
    rs_decline -∗ runtime w err -∗
    (object_post runtime owned (rs_missing protocol x err w) (val_of_loc (rs_declined env))
       -∗ Φ (val_of_loc (rs_declined env))) -∗
    WPs Goto "#2" {{ rs_blocks env f, Φ }}.
  Proof.
    iIntros "#Hclear #Hdecline Hw Hnext".
    rich_slot_jump. wps_bind.
    iApply (wp_wand with "(Hclear Hw)"). iIntros (v) "Hpost".
    iDestruct "Hpost" as (after Hclear) "Hw".
    iApply wps_exprs. iApply step_fupd_intro; first done. iModIntro.
    iMod ("Hdecline" with "Hw") as "[Href Hw]".
    iApply wps_return. iApply "Hnext".
    iExists (Returned (declined_object protocol)), after. by iFrame.
  Qed.
End Lookup.
