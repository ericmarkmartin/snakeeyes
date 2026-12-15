From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result DictWalk.
From SnakeEyes.Iris Require Import Contract DictWalk.
From SnakeEyes.CAPI Require Import Unary Reference Binding ObjectCall Ssize.

Section Walk.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : walk_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition dict_proxy_spec (api : loc) :=
    generic_proxy_spec model runtime receiver (object_binding owned_ref (call_ptr api)).

  (* PyArg_ValidateKeywordArguments returns 1 on success and 0 on error. *)
  Definition keyword_spec (api : loc) :=
    generic_keyword_spec model runtime receiver (caesium_binding (call_ptr api)
      (λ v out, val_to_Z v i32 = Some (encode_result (λ _ : unit, 1) 0 out).1)).

  Definition borrow_output (l : loc) (old : option val) w (item : option O) : iProp Σ :=
    match old with
    | None => ⌜l = NULL_loc⌝%I
    | Some saved =>
        match item with
        | None => (⌜has_layout_loc l void* ∧ has_layout_val saved void*⌝ ∗ l ↦ saved)%I
        | Some x => (∃ v, ⌜has_layout_loc l void* ∧ borrowed live address w (Some x) v⌝ ∗ l ↦ v)%I
        end
    end.

  Definition dict_next_binding (api : loc) : binding Σ (loc * loc * loc * loc) bool :=
    caesium_binding (λ a : loc * loc * loc * loc, Call (Val api) [Val a.1.1.1; Val a.1.1.2; Val a.1.2; Val a.2])
      (λ v found, val_to_Z v i32 = Some (bool_to_Z found)).

  Definition dict_next_spec api :=
    walk_spec model runtime receiver (max_int ssize_t) number borrow_output (dict_next_binding api).

  Lemma wp_next_count api p pos obj w err xs i :
    positions model w obj = Some xs -> Z.of_nat (length xs) <= max_int ssize_t ->
    dict_next_spec api -∗ receiver p obj -∗ runtime w err -∗ number pos i -∗
    WP Call (Val api) [Val p; Val pos; Val NULL_loc; Val NULL_loc]
    {{ v, receiver p obj ∗ runtime w err ∗
      match dict_next xs i with
      | None => ⌜val_to_Z v i32 = Some 0⌝ ∗ number pos i
      | Some (j,_) => ⌜val_to_Z v i32 = Some 1⌝ ∗ number pos j
      end }}.
  Proof.
    iIntros (Hxs Hbound) "#Hapi Hp Hw Hpos".
    iPoseProof ("Hapi" $! p pos NULL_loc NULL_loc None None obj w err xs i
      with "[//] [//] Hp Hw Hpos [//] [//]") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hpost".
    iDestruct "Hpost" as (found Hv) "($ & $ & Hpos)".
    destruct (dict_next xs i) as [[j [k x]]|]; iDestruct "Hpos" as "(-> & $ & _)"; done.
  Qed.
End Walk.
