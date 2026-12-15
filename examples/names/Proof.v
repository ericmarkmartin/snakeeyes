From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Lookup Names.
Require SnakeEyes.Iris.Names.
From SnakeEyes.CAPI Require Import Unary Binary Ternary Names CString Reference.
From SnakeEyes.Examples.Names Require Import Code.

Inductive operation := Read (kind : lookup_kind) | Has (kind : lookup_kind) (policy : error_policy)
                     | Borrow | Delete (target : name_target).

Definition named_client op :=
  match op with
  | Read Attribute => impl_client_get_attr
  | Read Item => impl_client_get_item
  | Has Attribute Propagate => impl_client_check_attr
  | Has Item Propagate => impl_client_check_item
  | Has Attribute ReportUnraisable => impl_client_has_attr
  | Has Item ReportUnraisable => impl_client_has_item
  | Borrow => impl_client_dict_get
  | Delete AttrName => impl_client_del_attr
  | Delete ItemName => impl_client_del_item
  | Delete DictName => impl_client_del_dict
  end.

Definition set_client target :=
  match target with
  | AttrName => impl_client_set_attr | ItemName => impl_client_set_item | DictName => impl_client_set_dict
  end.
Definition lookup_client target :=
  match target with
  | AttrName => impl_client_optional_attr | ItemName => impl_client_optional_item | DictName => impl_client_dict_ref
  end.

Section Clients.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : name_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition valid op w x :=
    match op with
    | Borrow => valid_target model DictName w x
    | Delete target => valid_target model target w x
    | _ => True
    end.

  Definition post op :=
    match op with
    | Read kind => read_post model runtime owned_ref kind
    | Has kind policy => has_post model runtime kind policy
    | Borrow => borrow_post model runtime live address
    | Delete target => write_post model runtime target None
    end.

  Lemma wp_named_client op client api p q x bytes w :
    valid op w x -> fntbl_entry client (named_client op api) -∗
    named_spec runtime receiver (valid op) (post op) api -∗
    receiver p x -∗ cstring q bytes -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ cstring q bytes ∗ post op x bytes w v }}.
  Proof.
    iIntros (Hok) "Hfn #Hapi Hp Hq Hw".
    have Hbody : named_client op api = binary_forwarder api by destruct op as [[]|[] []| |[]]; done.
    rewrite Hbody. iApply (wp_forward_pair with "Hfn"). iApply ("Hapi" with "[] Hp Hq Hw"). done.
  Qed.

  Lemma wp_set_client target client api p q r x bytes value w :
    valid_target model target w x -> fntbl_entry client (set_client target api) -∗
    set_name_spec model runtime receiver target api -∗
    receiver p x -∗ cstring q bytes -∗ receiver r value -∗ runtime w None -∗
    WP call_three client p (val_of_loc q) r {{ v, receiver p x ∗ cstring q bytes ∗ receiver r value ∗
      write_post model runtime target (Some value) x bytes w v }}.
  Proof.
    iIntros (Hok) "Hfn #Hapi Hp Hq Hr Hw".
    iPoseProof ("Hapi" with "[] Hp Hq Hr Hw") as "Hcall"; first done.
    destruct target; iApply (wp_forward_three client api PtrOp with "Hfn Hcall");
      (apply val_of_loc_n_length || apply mem_cast_id_loc).
  Qed.

  Lemma wp_lookup_client target client api p q slot x bytes w :
    valid_target model target w x -> fntbl_entry client (lookup_client target api) -∗
    lookup_name_spec model runtime receiver owned_ref target api -∗
    receiver p x -∗ cstring q bytes -∗ slot ↦|void*| -∗ runtime w None -∗
    WP call_three client p (val_of_loc q) slot {{ v, receiver p x ∗ cstring q bytes ∗
      lookup_post model runtime owned_ref target x bytes slot w v }}.
  Proof.
    iIntros (Hok) "Hfn #Hapi Hp Hq Hslot Hw".
    iPoseProof ("Hapi" with "[] Hp Hq Hslot Hw") as "Hcall"; first done.
    destruct target; iApply (wp_forward_three client api PtrOp with "Hfn Hcall");
      (apply val_of_loc_n_length || apply mem_cast_id_loc).
  Qed.

  Lemma wp_decode_client (intern : bool) client api q bytes w :
    let how := if intern then Intern else Decode in
    fntbl_entry client ((if intern then impl_client_intern else impl_client_unicode) api) -∗
    decode_spec model runtime owned_ref how api -∗ cstring q bytes -∗ runtime w None -∗
    WP call_ptr client q {{ v, cstring q bytes ∗
      object_post runtime owned_ref (decode_name model how bytes w) v }}.
  Proof.
    iIntros (how) "Hfn #Hapi Hq Hw". destruct intern; iApply (wp_forward_ptr with "Hfn");
      iApply ("Hapi" with "Hq Hw").
  Qed.

  Lemma wp_named_reporting kind client api p q x bytes w :
    fntbl_entry client (named_client (Has kind ReportUnraisable) api) -∗
    named_spec runtime receiver (valid (Has kind ReportUnraisable))
      (post (Has kind ReportUnraisable)) api -∗
    receiver p x -∗ cstring q bytes -∗ runtime w None -∗
    WP call_pair client p q {{ v, receiver p x ∗ cstring q bytes ∗ ∃ (b : bool) after,
      ⌜named_presence model kind ReportUnraisable x bytes w (Returned b) after⌝ ∗
      ⌜val_to_Z v i32 = Some (if b then 1 else 0)⌝ ∗ runtime after None }}.
  Proof.
    iIntros "Hfn Hapi Hp Hq Hw".
    iPoseProof (wp_reporting model runtime receiver kind api p q x bytes w
      with "Hapi Hp Hq Hw") as "H".
    destruct kind; by iApply (wp_forward_pair with "Hfn H").
  Qed.

  Lemma wp_named_exact_dict client api p q slot x bytes w :
    Iris.Names.routes_to_dict model x bytes w ->
    fntbl_entry client (impl_client_optional_item api) -∗
    lookup_name_spec model runtime receiver owned_ref ItemName api -∗
    receiver p x -∗ cstring q bytes -∗ slot ↦|void*| -∗ runtime w None -∗
    WP call_three client p (val_of_loc q) slot {{ v, receiver p x ∗ cstring q bytes ∗
      lookup_post model runtime owned_ref DictName x bytes slot w v }}.
  Proof.
    iIntros (Hroute) "Hfn Hapi Hp Hq Hslot Hw".
    iApply (wp_forward_three client api PtrOp with "Hfn");
      [apply val_of_loc_n_length|apply mem_cast_id_loc|].
    by iApply (wp_item_as_dict with "Hapi Hp Hq Hslot Hw").
  Qed.
End Clients.
