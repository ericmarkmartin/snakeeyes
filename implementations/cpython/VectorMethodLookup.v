From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods Calls VectorArguments VectorCall.
From SnakeEyes.CAPI Require Import Stack Branch PointerArray Reference VectorCount VectorCall.
From SnakeEyes.CPython Require Import Fields VectorDispatchFrame VectorMethodFrame VectorMethodArgs.

Local Open Scope string_scope.

Definition vm_get_call (get arr name dst : loc) :=
  (Call (Val get)
    [@{expr} use{PtrOp} ((!{PtrOp} (Val arr)) at_offset{void*, PtrOp, IntOp i32} (i2v 0 i32));
      use{PtrOp} (Val name); &(Val dst)])%E.

Definition vm_unbound {Id E} (out : api_result (Id * bool) E) :=
  match out with Returned found => found.2 | Raised _ => false end.

Section Lookup.
  Context {W Key S E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable target_owned : loc -> method_target Id -> iProp Σ.
  Variable address : Id -> loc.

  Local Notation inputs := (arguments receiver address MethodEntry).

  Definition vm_output x dst (out : api_result (Id * bool) E) : iProp Σ :=
    match out with
    | Returned found =>
        ∃ fn, dst ↦ val_of_loc fn ∗ loc_in_bounds fn 0 ∗ target_owned fn (selected_target x found)
    | Raised _ =>
        ∃ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗ dst ↦ v
    end%I.

  (* The input cell starts at NULL. Failure can leave it untouched
     or supply an alternative representation of the null result. *)
  Definition vm_get_method (get : loc) : iProp Σ :=
    (□ ∀ p name x w dst, ⌜is_text (calls m) w name⌝ -∗ ⌜has_layout_loc dst void*⌝ -∗
      dst ↦ val_of_loc NULL_loc -∗ receiver (address x) x -∗ receiver p name -∗ runtime w None -∗
      WP Call (Val get) [Val (address x); Val p; Val dst] {{ flag,
        ∃ out after, ⌜lookup_method m x name w out after⌝ ∗
          ⌜val_to_Z flag i32 = Some (bool_to_Z (vm_unbound out))⌝ ∗ vm_output x dst out ∗
          receiver (address x) x ∗ receiver p name ∗ runtime after (pending out) }})%I.

  Lemma wp_vm_get get f p fr name names x a w (Φ : val -> iProp Σ) :
    vm_layout f -> is_text (calls m) w name ->
    vm_get_method get -∗ vm_args f p fr -∗ vm_fn f ↦ val_of_loc NULL_loc -∗
    receiver p name -∗ inputs fr names (vm_input x a) -∗ runtime w None -∗
    (∀ flag out after, ⌜lookup_method m x name w out after⌝ -∗
       ⌜val_to_Z flag i32 = Some (bool_to_Z (vm_unbound out))⌝ -∗
       vm_output x (vm_fn f) out -∗ vm_args f p fr -∗
       receiver p name -∗ inputs fr names (vm_input x a) -∗ runtime after (pending out) -∗
       Φ flag) -∗
    WP vm_get_call get (va_array (vm_base f)) (va_obj (vm_base f)) (vm_fn f) {{ Φ }}.
  Proof.
    iIntros (((Hp & Ha & _) & Hdst & _) Hname) "#Hget (Hp & Ha & Hn & Hk) Hdst
      Hname Hargs Hw Hnext".
    iDestruct (vm_receiver with "Hargs") as "([%Hx Hx] & (%Hbase & Hcell & _) & Hclose)".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hcell") as "#Hbounds".
    rewrite /vm_get_call. iApply wp_call_bind. iApply @wp_value. simpl. wp_bind.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha". wp_bind.
    iApply (wp_ptr_offset _ _ (values_pointer fr) _ _ 0); [apply val_to_of_loc|done|by rewrite offset_loc_0|].
    iNext. rewrite offset_loc_0.
    iApply (wp_deref with "Hcell"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc.
    iApply (wp_ptr_local _ _ _ Hp with "Hp"). iIntros "Hp". iApply @wp_value; first done.
    iPoseProof ("Hget" $! p name x w (vm_fn f) with "[] [] Hdst Hx Hname Hw") as "H"; try done.
    iApply (wp_wand with "H"). iIntros (flag) "Hout".
    iDestruct "Hout" as (out after Hlookup Hflag) "(Hout & Hx & Hname & Hw)".
    iDestruct ("Hclose" with "[$Hx] [$Hcell]") as "Hargs"; try done.
    by iApply ("Hnext" with "[] [] Hout [$Hp $Ha $Hn $Hk] Hname Hargs Hw").
  Qed.
End Lookup.
