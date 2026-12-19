From iris.base_logic.lib Require Import ghost_var.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Errors CacheProgram ExceptionFields ContextEdge.
From SnakeEyes.Iris Require Import Ownership ExceptionSlot.
From SnakeEyes.CAPI Require Import Unary Binary Reference HandleTable ExceptionFields ExceptionSlot.
Require SnakeEyes.CAPI.ArgsSlot.
From SnakeEyes.CPython Require Import ExceptionFieldPromote ExceptionSlotState
  ExceptionSlotPointer ExceptionSlotDrop ExceptionSlotEffect ExceptionPointerApi ExceptionArgsWrite.
From SnakeEyes.Examples.Fields Require Import Code.
Require SnakeEyes.Examples.Fields.Args.

Section API.
  Context {W : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_varG Σ (W * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable site : context_site Id.
  Variable m : field_model W Id Id.
  Variable tab : table Id.
  Variable outside : Id -> nat.
  Local Notation src := (owner site).
  Local Notation ptr := (address tab).
  Local Notation old w := (Some (args m w src)).
  Local Notation row := (pointer_row site m Args tab).
  Local Notation physical := (slot_physical site m Args tab outside row).
  Local Notation runtime := (ExceptionSlot.visible γ η site m Args physical).
  Local Notation current := (ExceptionSlot.state γ η site m Args physical).
  Local Notation receiver := (ExceptionSlot.receiver γ site tab (λ _, emp%I)).
  Local Notation own := (ExceptionSlot.owned γ tab (λ _, emp%I)).
  Local Notation last := (slot_final γ η site m Args tab outside row).
  Local Notation dropped := (slot_after γ η site m Args tab outside row).
  Local Notation eligible w := (instance_of (view m) w src = Some src).

  Theorem wp_client_get_args client api e :
    identifies site m ->
    fntbl_entry client (impl_client_args api) -∗ exception_reads Args api e -∗
    getter_spec m runtime receiver own Args client.
  Proof. apply (wp_client_pointer_get γ η site m Args tab outside). Qed.

  Variable write : W -> Id -> W.
  Definition args_commits := ∀ w x, eligible w -> commit m Args src (Some x) w (write w x).

  Definition args_cleanup dealloc :=
    (□ ∀ w x rs err, ⌜eligible w⌝ -∗
      quiet_drop site m Args row (write w x) err (old w) ∗
      last dealloc (old w) (write w x) rs err (dropped (write w x) rs err (old w)))%I.

  Lemma args_setter api cast inc xdec dealloc :
    args_commits ->
    args_writes api cast inc xdec dealloc -∗ args_cleanup dealloc -∗
    ArgsSlot.setter γ η site m tab physical (λ _, emp%I) api.
  Proof.
    intros Hcommit. iIntros "#Hapi #Hclean !>" (w rs err x Hw).
    iDestruct ("Hclean" $! w x rs err with "[//]") as "[Hquiet Hlast]".
    by iApply (wp_PyException_SetArgs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (Hcommit w x Hw) with "Hapi Hquiet Hlast").
  Qed.

  Theorem wp_client_set_args client api cast inc xdec dealloc :
    (∀ w x e, instance_of (view m) w x = Some e -> x = src ∧ e = src) ->
    args_commits ->
    fntbl_entry client (impl_client_set_args api) -∗
    args_writes api cast inc xdec dealloc -∗ args_cleanup dealloc -∗
    set_args_spec m runtime own client.
  Proof.
    iIntros (Honly Hcommit) "Hfn Hapi Hclean".
    iApply (ArgsSlot.setter_api γ η site m tab physical (λ _, emp%I) client Honly).
    iApply (Args.wp_setter with "Hfn"). by iApply (args_setter with "Hapi Hclean").
  Qed.

  (* Read the field again after possible cleanup of the old tuple.
     The history may name a different target on the second call. *)
  Theorem wp_args_read_back put fetch writer reader e cast inc xdec dealloc w rs err x :
    eligible w -> (∀ t, replace m Args src (Some x) w err t -> eligible t) ->
    args_commits ->
    fntbl_entry put (impl_client_set_args writer) -∗
    fntbl_entry fetch (impl_client_args reader) -∗
    args_writes writer cast inc xdec dealloc -∗ args_cleanup dealloc -∗
    exception_reads Args reader e -∗ own (ptr src) src -∗ own (ptr x) x -∗
    current w rs err -∗ WP call_pair put (ptr src) (ptr x) {{ _,
      ∃ t, ⌜replace m Args src (Some x) w err t⌝ ∗ WP call_ptr fetch (ptr src) {{ v,
        own (ptr src) src ∗ own (ptr x) x ∗ optional_ref own (old t) v ∗
        current t (register rs (old t)) err }} }}.
  Proof.
    iIntros (Hw Hstill Hcommit) "Hput Hfetch Hapi Hclean Hread".
    iApply (Args.wp_read_back γ η site m tab physical (λ _, emp%I) put fetch writer reader
      w rs err x Hw Hstill with "Hput Hfetch [Hapi Hclean] [Hread]").
    - by iApply (args_setter with "Hapi Hclean").
    - by iApply (pointer_getter with "Hread").
  Qed.
End API.
