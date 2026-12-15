From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Objects.

From SnakeEyes.CAPI Require Import Unary Binding.
From SnakeEyes.Iris Require Import Contract Ownership Size.

Section Size.
  Context `{!refinedcG Σ}.
  Context {World Object Slot Exception : Type}.
  Variable lookup : World -> Object -> option Slot.
  Variable missing_error : Object -> World -> Exception -> World -> Prop.
  Variable invoke : Slot -> Object -> World ->
    api_result (length_value (max_int ssize_t)) Exception -> World -> Prop.
  Variable runtime : World -> option Exception -> iProp Σ.
  (* The binding supplies evidence that this pointer denotes a live object. *)
  Variable receiver : loc -> Object -> iProp Σ.

  Definition size_post p o w v : iProp Σ :=
    (∃ r err after, ⌜val_to_Z v ssize_t = Some r⌝ ∗
       ⌜size_call (max_int ssize_t) lookup missing_error invoke o w r err after⌝ ∗
       receiver p o ∗ runtime after err)%I.

  Definition size_spec (size : loc) : iProp Σ :=
    (□ ∀ p o w, receiver p o -∗ runtime w None -∗
        WP call_ptr size p {{ size_post p o w }})%I.

  Definition size_encoding (v : val) (out : api_result (length_value (max_int ssize_t)) Exception) :=
    val_to_Z v ssize_t = Some (encode_result length_Z (-1) out).1.

  Definition size_binding (size : loc) :
      binding Σ loc (api_result (length_value (max_int ssize_t)) Exception) :=
    caesium_binding (call_ptr size) size_encoding.

  (* Keep the old ABI-level postcondition available to existing clients.
     The bridge recovers the witness of length_call in each direction. *)
  Theorem size_spec_equiv size :
    size_spec size ⊣⊢ generic_size_spec (max_int ssize_t) lookup missing_error invoke
                                       runtime receiver (size_binding size).
  Proof.
    iSplit.
    - iIntros "#Hsize !>" (p o w) "Hp Hw".
      iApply (wp_wand with "(Hsize Hp Hw)"). iIntros (v) "Hv".
      iDestruct "Hv" as (r err after Hr Hcall) "[Hp Hw]".
      destruct Hcall as (out & Hout & Hencode). iExists out. iSplit.
      + iPureIntro. by rewrite /size_encoding Hencode.
      + iExists after. iFrame "Hp". destruct out; inversion Hencode; subst; by iFrame.
    - iIntros "#Hsize !>" (p o w) "Hp Hw".
      iPoseProof ("Hsize" with "Hp Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "Hv".
      iDestruct "Hv" as (out Hr) "Hout".
      iDestruct "Hout" as (after Hcall) "[Hp Hw]".
      iExists (encode_result length_Z (-1) out).1, (pending_error out), after.
      iFrame. iSplit; first done. iPureIntro.
      exists out. split; [exact Hcall|by destruct out].
  Qed.

  Lemma wp_size_result size p o w :
    size_spec size -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr size p {{ v, ∃ r err after,
      ⌜val_to_Z v ssize_t = Some r⌝ ∗
      ⌜(0 <= r <= max_int ssize_t /\ err = None) \/
        (r = -1 /\ exists e, err = Some e)⌝ ∗ receiver p o ∗ runtime after err }}.
  Proof.
    iIntros "Hapi Hp Hw". iEval (rewrite size_spec_equiv) in "Hapi".
    iPoseProof (run_size_result with "Hapi Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hv".
    iDestruct "Hv" as (out Hr after) "(Hp & Hw & %Hrange)".
    destruct out as [n|e].
    - iExists (length_Z n), None, after. iFrame. iPureIntro. auto.
    - iExists (-1), (Some e), after. iFrame. iPureIntro. eauto.
  Qed.

  Lemma wp_size_known_length size p o w s n :
    lookup w o = Some s ->
    (forall out after, invoke s o w out after ->
       out = Returned n /\ after = w) ->
    size_spec size -∗ receiver p o -∗ runtime w None -∗
    WP call_ptr size p {{ v, ⌜val_to_Z v ssize_t = Some (length_Z n)⌝ ∗ receiver p o ∗ runtime w None }}.
  Proof.
    iIntros (Hslot Hlength) "Hapi Hp Hw". iEval (rewrite size_spec_equiv) in "Hapi".
    iPoseProof (run_size_known_length (max_int ssize_t) lookup missing_error invoke
      runtime receiver (size_binding size) p o w s n Hslot Hlength with "Hapi Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hv".
    iDestruct "Hv" as (out Hr) "(-> & $ & $)". done.
  Qed.
End Size.

Section Tuple.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ}.
  Context {W Slot E : Type}.
  Variable objects : W -> object_heap Id.
  Variable lookup_class : W -> Id -> option Slot.
  Variable missing_error : Id -> W -> E -> W -> Prop.
  Variable invoke : Slot -> Id -> W ->
    api_result (length_value (max_int ssize_t)) E -> W -> Prop.
  Variable γ : object_names.
  Variable exception_object : E -> Id.
  Variable rest : W -> option E -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Let runtime := graph_runtime objects γ exception_object rest.

  (* An ordinary C call can use the shared object graph. A tuple fact
     alone is insufficient because a subclass can override __len__. *)
  Lemma wp_size_known_tuple size p x w q d items slot :
    kind d = TupleItems items ->
    lookup_class w (class_id d) = Some slot ->
    tuple_slot (max_int ssize_t) objects invoke slot ->
    size_spec (class_lookup objects lookup_class) missing_error invoke runtime receiver size -∗
    object_fact γ x q d -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr size p {{ v, ⌜val_to_Z v ssize_t = Some (Z.of_nat (length items))⌝ ∗
      object_fact γ x q d ∗ receiver p x ∗ runtime w None }}.
  Proof.
    iIntros (Hkind Hlookup Hslot) "Hapi Hd Hp Hw".
    iEval (rewrite size_spec_equiv) in "Hapi".
    iPoseProof (run_tuple_size (max_int ssize_t) objects lookup_class missing_error invoke
      γ exception_object rest receiver (size_binding size) p x w q d items slot
      Hkind Hlookup Hslot with "Hapi Hd Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hv".
    iDestruct "Hv" as (out Hr) "(Hresult & $ & $ & $)".
    iDestruct "Hresult" as (n) "Hresult". iDestruct "Hresult" as %[Hout Hn]. subst out.
    iPureIntro. rewrite -Hn. exact Hr.
  Qed.
End Tuple.
