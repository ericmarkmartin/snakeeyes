From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Ternary Stack StackThree.
From SnakeEyes.CPython Require Import Fields IndexError MethodDispatch SlotTpCallCode.

Local Open Scope string_scope.

Record st_symbols := SlotCallSymbols {
  st_runtime : loc; st_dec : loc; st_invoke : loc; st_prepend : loc;
  st_get : loc; st_lookup : loc
}.

Definition st_body e :=
  impl_slot_tp_call (st_runtime e) (st_dec e) (st_invoke e)
    (st_prepend e) (st_get e) (st_lookup e).

(* The C slot uses the static interned identifier, independent of
   the object's instance dictionary and of the caller's local names. *)
Definition st_name_expr (r : loc) :=
  (((((((Val r at{struct_runtime} "static_objects")
    at{struct_statics} "singletons") at{struct_singletons} "strings")
    at{struct_strings} "identifiers") at{struct_identifiers} "_py___call__")
    at{struct_call_name} "_ascii") at{struct_literal_ascii} "ob_base")%E.

Definition st_name (r : loc) :=
  ((((((r at{struct_runtime}ₗ "static_objects")
    at{struct_statics}ₗ "singletons") at{struct_singletons}ₗ "strings")
    at{struct_strings}ₗ "identifiers") at{struct_identifiers}ₗ "_py___call__")
    at{struct_call_name}ₗ "_ascii") at{struct_literal_ascii}ₗ "ob_base".

Record st_frame := SlotCallFrame {
  st_self : loc; st_tuple : loc; st_keywords : loc; st_result : loc;
  st_method : loc; st_thread : loc; st_unbound : loc
}.

Definition st_layout f :=
  has_layout_loc (st_self f) void* ∧ has_layout_loc (st_tuple f) void* ∧
  has_layout_loc (st_keywords f) void* ∧ has_layout_loc (st_unbound f) (it_layout i32).

Definition st_blocks e f :=
  subst_stmt [("self", val_of_loc (st_self f)); ("args", val_of_loc (st_tuple f));
    ("kwds", val_of_loc (st_keywords f)); ("res", val_of_loc (st_result f));
    ("meth", val_of_loc (st_method f)); ("tstate", val_of_loc (st_thread f));
    ("unbound", val_of_loc (st_unbound f))] <$> f_code (st_body e).

Ltac st_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Lemma st_read_name rt :
    loc_in_bounds rt (ly_size struct_runtime) -∗
    subobject (st_name_expr rt) (st_name rt) struct__object.
  Proof.
    iIntros "#Hr". rewrite /st_name_expr /st_name.
    do 7 (iApply read_subobject; first by eexists).
    iIntros "!>" (Φ) "HΦ". iApply @wp_value. by iApply "HΦ".
  Qed.

  Definition st_inputs f p a k :=
    (st_self f ↦ val_of_loc p ∗ st_tuple f ↦ val_of_loc a ∗ st_keywords f ↦ val_of_loc k)%I.

  Definition st_params f :=
    (st_self f ↦|void*| ∗ st_tuple f ↦|void*| ∗ st_keywords f ↦|void*|)%I.

  Lemma st_forget f p a k : st_layout f -> st_inputs f p a k -∗ st_params f.
  Proof.
    iIntros ((Hp & Ha & Hk & _)) "(Hp & Ha & Hk)".
    iPoseProof (forget_pointer _ _ Hp with "Hp") as "Hp".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_pointer _ _ Hk with "Hk") as "Hk". by iFrame.
  Qed.

  Definition st_post f (Φ : val -> iProp Σ) v :=
    (st_params f ∗ st_result f ↦|void*| ∗ st_method f ↦|void*| ∗
      st_thread f ↦|void*| ∗ st_unbound f ↦|it_layout i32| ∗ Φ v)%I.

  Lemma wp_st_frame e api p a k Φ :
    fntbl_entry api (st_body e) -∗
    (∀ f, ⌜st_layout f⌝ -∗ st_inputs f p a k -∗ st_result f ↦|void*| -∗
      st_method f ↦|void*| -∗ st_thread f ↦|void*| -∗ st_unbound f ↦|it_layout i32| -∗
      WPs Goto "#0" {{ st_blocks e f, st_post f Φ }}) -∗
    WP call_three api p (val_of_loc a) k {{ Φ }}.
  Proof.
    iIntros "Hapi Hbody".
    iApply (wp_three_frame _ "self" "args" "kwds" (st_body e) _ _ _ _ _ eq_refl eq_refl eq_refl with "Hapi").
    iIntros (b c d ls Hb Hc Hd) "Hb Hc Hd Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct ls as [|r [|m [|t [|u [|? ?]]]]]; try discriminate.
    iDestruct "Hlocals" as "(Hr & Hm & Ht & Hu & _)".
    iDestruct (heap_mapsto_layout_has_layout with "Hu") as %Hu.
    iPoseProof ("Hbody" $! (SlotCallFrame b c d r m t u)
      with "[] [$Hb $Hc $Hd] Hr Hm Ht Hu") as "Hbody".
    { iPureIntro. by repeat split. }
    iApply (wps_wand with "Hbody").
    iIntros (v) "((Hb & Hc & Hd) & Hr & Hm & Ht & Hu & Hout)". simpl. by iFrame.
  Qed.
End Frame.
