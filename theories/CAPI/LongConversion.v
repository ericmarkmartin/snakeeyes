From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Integral LongLiteral LongConversion.
From SnakeEyes.Iris Require Import Contract LongConversion.
From SnakeEyes.CAPI Require Import Unary Reference Binding ObjectCall.
Require SnakeEyes.CAPI.AsciiConversion.

(* In this LP64 binding a signed cast can produce a negative address.
   Compare its low 64 bits with the unsigned logical result. *)
Definition pointer_half := (2 ^ 63)%Z.
Definition numeric {E} v (out : api_result Z E) :=
  match out with
  | Raised _ => val_to_loc v = Some NULL_loc
  | Returned n =>
      if decide (n = 0) then val_to_loc v = Some NULL_loc
      else ∃ p, val_to_loc v = Some p ∧ p.2 mod (2 * pointer_half) = n
  end.
Definition exact v p := val_to_loc v = Some p.

(* A live fragment can start elsewhere in the same allocation. This
   permits interior and one-past pointers without dereferencing them. *)
Record storage := Storage { owner : loc; share : Qp; contents : val }.

Section LongConversion.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : long_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable origin : O -> loc -> iProp Σ.

  Definition info_api (api : loc) :=
    info_spec model runtime (object_binding owned_ref (λ _ : unit, Call (Val api) [])).

  (* None as the old value means a NULL output argument. A supplied
     slot preserves every old byte until the parser actually writes. *)
  Definition end_slot (p : loc) input (old : option val) written : iProp Σ :=
    match old with
    | None => ⌜p = NULL_loc⌝%I
    | Some v =>
        match written with
        | None => (⌜has_layout_loc p void* ∧ has_layout_val v void*⌝ ∗ p ↦ v)%I
        | Some pos => AsciiConversion.written p input pos
        end
    end.

  Definition parse_entry (api : loc) : binding Σ (loc * Qp * loc * val) (api_result O E) :=
    object_binding owned_ref (λ a : loc * Qp * loc * val,
      Call (Val api) [Val a.1.1.1; Val a.1.2; Val a.2]).

  Definition parse_api api :=
    parse_spec model runtime AsciiConversion.name end_slot AsciiConversion.radix (parse_entry api).

  Lemma wp_decimal api p q input lit w :
    parse 10 input = Parsed lit -> count lit <= 6000 ->
    parse_api api -∗ AsciiConversion.name (p,q) input -∗ runtime w None -∗
    WP Call (Val api) [Val p; Val NULL_loc; Val (i2v 10 i32)] {{ v,
      AsciiConversion.name (p,q) input ∗
      object_post runtime owned_ref (decimal_result model input) v }}.
  Proof.
    iIntros (Hparse Hcount) "Hapi Hp Hw".
    iPoseProof (run_decimal model runtime AsciiConversion.name end_slot AsciiConversion.radix
      (parse_entry api) (p,q) NULL_loc (i2v 10 i32) input None lit w Hparse Hcount
      with "Hapi Hp [] Hw") as "Hcall"; [done|done|].
    iApply (wp_wand with "Hcall"). iIntros (v) "H".
    iDestruct "H" as (out) "(Href & $ & H)".
    iDestruct "H" as (after written Hout) "[_ Hw]".
    iExists out, after. iSplit; first done. destruct out; by iFrame.
  Qed.

  Definition access (p : loc) n (s : option storage) : iProp Σ :=
    (⌜p.2 = n⌝ ∗
      match s with
      | None => ⌜p = NULL_loc⌝
      | Some mem => ⌜(owner mem).1 = p.1 ∧ contents mem ≠ []⌝ ∗
          loc_in_bounds p 0 ∗ owner mem ↦{share mem} contents mem
      end)%I.

  Lemma access_alive p n mem :
    access p n (Some mem) -∗ alloc_alive_loc p.
  Proof.
    iIntros "(_ & [%Hid %Hdata] & _ & Hbytes)".
    iApply (alloc_alive_loc_mono (owner mem) p Hid).
    iApply (heap_mapsto_alive with "Hbytes"). by destruct (contents mem).
  Qed.

  Definition pointer_entry (api : loc) : binding Σ loc val := projected_binding (call_ptr api) id.

  Definition from_api (api : loc) :=
    from_spec model pointer_half runtime access origin (object_binding owned_ref (call_ptr api)).

  Definition as_api (api : loc) :=
    as_spec model pointer_half runtime receiver numeric (pointer_entry api).

  Definition recover_api (api : loc) :=
    recover_spec model pointer_half runtime access origin receiver exact (pointer_entry api).

  Definition borrow := borrow_integer receiver owned_ref wp_if_precond.

  Definition start take drop p n s w v : iProp Σ :=
    (∃ h, ⌜val_to_loc v = Some h⌝ ∗ wp_if_precond h ∗
      ((⌜h = NULL_loc⌝ ∗ ∃ e, restored model pointer_half runtime access p n s w (Raised e)) ∨
       (⌜h.2 ≠ 0⌝ ∗ WP call_ptr take h {{ ptr, ⌜val_to_loc ptr = Some p⌝ ∗
          WP Call (Val drop) [Val v] {{ _,
            restored model pointer_half runtime access p n s w (Returned n) }} }})))%I.

  Lemma wp_start make take drop p n s w :
    0 <= n < 2 * pointer_half ->
    from_api make -∗ recover_api take -∗ decref_spec runtime owned_ref (release model) drop -∗
    borrow -∗ access p n s -∗ runtime w None -∗
    WP call_ptr make p {{ start take drop p n s w }}.
  Proof.
    iIntros (Hn) "Hmake Htake Hdrop Hborrow Hp Hw".
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    iPoseProof (run_roundtrip model pointer_half runtime access origin receiver owned_ref
      pointer_value exact wp_if_precond (pointer_entry make) (pointer_entry take)
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt)) p n s w Hn
      with "Hmake Htake Hdrop Hborrow Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[[%Hv Herror]|H]".
    - iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      iLeft. by iFrame.
    - iDestruct "H" as (h [Hv Hnz]) "[Htest Hcall]". iExists h.
      iSplit; first done. iFrame "Htest". iRight. iSplit; first done. done.
  Qed.
End LongConversion.
