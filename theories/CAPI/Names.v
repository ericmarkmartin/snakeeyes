From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Lookup Names.
Require SnakeEyes.Iris.Names.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Status Reference CString Binding ObjectCall Keyed.

Section Names.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : name_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition decode_spec how (api : loc) : iProp Σ :=
    (□ ∀ q bytes w, cstring q bytes -∗ runtime w None -∗
      WP call_ptr api q {{ v, cstring q bytes ∗ object_post runtime owned_ref (decode_name model how bytes w) v }})%I.

  Definition named_spec (valid : W -> O -> Prop)
      (post : O -> list Z -> W -> val -> iProp Σ) (api : loc) : iProp Σ :=
    (□ ∀ p q x bytes w, ⌜valid w x⌝ -∗ receiver p x -∗ cstring q bytes -∗ runtime w None -∗
      WP call_pair api p q {{ v, receiver p x ∗ cstring q bytes ∗ post x bytes w v }})%I.

  Definition read_post kind x bytes w := object_post runtime owned_ref (read_name model kind x bytes w).
  Definition has_post kind policy x bytes w v : iProp Σ :=
    (∃ out after, ⌜named_presence model kind policy x bytes w out after⌝ ∗
      int_result runtime bool_code out after v)%I.
  Definition borrow_post x bytes w v : iProp Σ :=
    (∃ item after, ⌜dict_borrow model x bytes w item after⌝ ∗
      ⌜borrowed live address after item v⌝ ∗ runtime after None)%I.
  Definition write_post target value x bytes w v : iProp Σ :=
    (∃ out after, ⌜name_write model target x bytes value w out after⌝ ∗
      int_result runtime status_code out after v)%I.

  Definition set_name_spec target (api : loc) : iProp Σ :=
    (□ ∀ p q r x bytes value w, ⌜valid_target model target w x⌝ -∗
      receiver p x -∗ cstring q bytes -∗ receiver r value -∗ runtime w None -∗
      WP call_three api p (val_of_loc q) r {{ v, receiver p x ∗ cstring q bytes ∗ receiver r value ∗
        write_post target (Some value) x bytes w v }})%I.

  Definition lookup_post target x bytes slot w status : iProp Σ :=
    (∃ out after (ptr : loc), ⌜name_lookup model target x bytes w out after⌝ ∗
      ⌜val_to_Z status i32 = Some (optional_status out)⌝ ∗ slot ↦ val_of_loc ptr ∗
      let '(value, err) := encode_result id None out in
      optional_ref owned_ref value (val_of_loc ptr) ∗ runtime after err)%I.

  Definition lookup_name_spec target (api : loc) : iProp Σ :=
    (□ ∀ p q slot x bytes w, ⌜valid_target model target w x⌝ -∗
      receiver p x -∗ cstring q bytes -∗ slot ↦|void*| -∗ runtime w None -∗
      WP call_three api p (val_of_loc q) slot {{ v, receiver p x ∗ cstring q bytes ∗
        lookup_post target x bytes slot w v }})%I.

  Theorem decode_spec_equiv how api :
    decode_spec how api ⊣⊢ Iris.Names.decode_spec model runtime cstring how
      (object_binding owned_ref (call_ptr api)).
  Proof.
    exact (object_call_equiv runtime cstring owned_ref (call_ptr api) (decode_name model how)).
  Qed.

  Theorem read_spec_equiv kind api :
    named_spec (λ _ _, True%type) (read_post kind) api ⊣⊢
    Iris.Names.read_spec model runtime receiver cstring kind
      (object_binding owned_ref (key_expr api)).
  Proof.
    exact (object_keyed_equiv runtime receiver owned_ref cstring Iris.Names.any
      (read_name model kind) api).
  Qed.

  Theorem has_spec_equiv kind policy api :
    named_spec (λ _ _, True%type) (has_post kind policy) api ⊣⊢
    Iris.Names.has_spec model runtime receiver cstring kind policy
      (int_binding bool_code (key_expr api)).
  Proof.
    exact (int_keyed_equiv runtime receiver cstring Iris.Names.any
      (named_presence model kind policy) bool_code api).
  Qed.

  Theorem delete_spec_equiv target api :
    named_spec (valid_target model target) (write_post target None) api ⊣⊢
    Iris.Names.delete_spec model runtime receiver cstring target
      (int_binding status_code (key_expr api)).
  Proof.
    exact (int_keyed_equiv runtime receiver cstring (Iris.Names.valid model target)
      (λ x k, name_write model target x k None) status_code api).
  Qed.

  Theorem set_name_spec_equiv target api :
    set_name_spec target api ⊣⊢ Iris.Names.set_spec model runtime receiver cstring target
      (int_binding status_code (assign_expr api)).
  Proof.
    exact (assign_equiv runtime receiver cstring (Iris.Names.valid model target)
      (λ x k y, name_write model target x k (Some y)) api).
  Qed.

  Theorem lookup_name_spec_equiv target api :
    lookup_name_spec target api ⊣⊢ Iris.Names.lookup_spec model runtime receiver cstring target
      (optional_entry owned_ref api).
  Proof.
    exact (output_keyed_equiv runtime receiver owned_ref cstring (Iris.Names.valid model target)
      (name_lookup model target) api).
  Qed.

  Theorem borrow_spec_equiv api :
    named_spec (valid_target model DictName) borrow_post api ⊣⊢
    Iris.Names.get_spec model runtime receiver cstring pointer_value live address
      (projected_binding (key_expr api) id).
  Proof.
    rewrite /Iris.Names.get_spec -(borrow_keyed_equiv runtime receiver cstring
      (Iris.Names.valid model DictName) live address (Iris.Names.borrow_action model) api).
    iSplit; iIntros "#Hapi !>" (p q x k w Hvalid) "Hp Hq Hw";
      iApply (wp_wand with "(Hapi [//] Hp Hq Hw)"); iIntros (v) "($ & $ & H)".
    - iDestruct "H" as (item after Hitem) "H". iExists (Returned item), after. by iFrame.
    - iDestruct "H" as ([item|e] after Hout) "H"; last done. iExists item, after. by iFrame.
  Qed.

  Lemma wp_reporting kind api p q x bytes w :
    named_spec (λ _ _, True%type) (has_post kind ReportUnraisable) api -∗
    receiver p x -∗ cstring q bytes -∗ runtime w None -∗
    WP call_pair api p q {{ v, receiver p x ∗ cstring q bytes ∗ ∃ (b : bool) after,
      ⌜named_presence model kind ReportUnraisable x bytes w (Returned b) after⌝ ∗
      ⌜val_to_Z v i32 = Some (if b then 1 else 0)⌝ ∗ runtime after None }}.
  Proof.
    iIntros "Hapi Hp Hq Hw". iEval (rewrite has_spec_equiv) in "Hapi".
    iPoseProof (Iris.Names.run_reporting model runtime receiver cstring kind
      (int_binding bool_code (key_expr api)) p q x bytes w with "Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hz) "($ & $ & H)". iDestruct "H" as (b after [-> Hstep]) "Hw".
    iExists b, after. by iFrame.
  Qed.

  Lemma wp_item_as_dict api p q slot x bytes w :
    Iris.Names.routes_to_dict model x bytes w ->
    lookup_name_spec ItemName api -∗
    receiver p x -∗ cstring q bytes -∗ slot ↦|void*| -∗ runtime w None -∗
    WP call_three api p (val_of_loc q) slot {{ v, receiver p x ∗ cstring q bytes ∗
      lookup_post DictName x bytes slot w v }}.
  Proof.
    iIntros (Hroute) "Hapi Hp Hq Hslot Hw".
    iEval (rewrite lookup_name_spec_equiv) in "Hapi".
    iPoseProof (Iris.Names.run_item_as_dict model runtime receiver cstring
      (optional_entry owned_ref api) p q x bytes w Hroute with "Hapi Hp Hq Hw") as "H".
    iApply (wp_wand with "(H Hslot)"). iIntros (v) "H".
    iDestruct "H" as (out ptr Hz) "(Hslot & Hptr & H)".
    iDestruct "H" as (after Hstep) "[[$ $] Hw]". iExists out, after, ptr.
    destruct out; by iFrame.
  Qed.
End Names.
