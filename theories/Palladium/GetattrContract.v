From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup BuiltinGetattr
  Interop CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Methods ItemCalls Interop BuiltinGetattr.
From SnakeEyes.Palladium Require Import ParticipantSum GetattrService GetattrRuns.

Section Contract.
  Context {W Id E Frame Native C K : Type}.
  Variable model : lookup_model W Id E.
  Variable reader : W -> Id.
  Variable arity : list Id -> W -> E -> W -> Prop.
  Variable p : procedures W Id E Frame Native C K.
  Local Notation service := (AttrService.service reader (is_missing model Attribute)
    (clear_missing model) arity).
  Variable member : participant_embedding service (program_part p).
  Local Notation m := (stack_semantics p).
  Local Notation tag := (member_label member tt).
  Hypothesis Hlookup : ∀ x n w r t, call m (reader w) [x;n] w r t <->
    get model Attribute x n w r t.
  Hypothesis Hslot : ∀ w x, direct_lookup model Attribute w x = None.

  Theorem getattr_entry f raw w r t :
    enter m tag f raw w r t <-> builtin_getattr model arity raw w r t.
  Proof.
    rewrite (member_getattr _ _ _ _ _ member).
    by apply AttrService.builtin.
  Qed.

  Corollary getattr_call f raw w :
    select p f raw w = tag ->
    ∀ r t, call m f raw w r t <-> builtin_getattr model arity raw w r t.
  Proof. intros H r t. rewrite (call_selected m _ _ _ _ H). apply getattr_entry. Qed.

  Context {Σ : gFunctors}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation args := (Id * list Id)%type.
  Local Notation result := (api_result Id E).

  (* The entry's selected Iris contract and the ordinary builtin
     action agree for every binding, including the operational stack.
     The returned default root is in addition to the argument loans. *)
  Theorem getattr_body_iff (entry : binding Σ args result) :
    body_spec m runtime hold tag entry ⊣⊢
      selected_item_spec runtime hold (positional_refs hold) hold (resolve m)
        (λ _ raw, builtin_getattr model arity raw) tag entry.
  Proof.
    iSplit; iIntros "#H !>" (f xs w Hsel) "Hf Hargs Hw";
      iApply (run_wand entry with "(H [//] Hf Hargs Hw)");
      iIntros (out) "Hr"; iDestruct "Hr" as (t Hrun) "Hrest"; iExists t;
      iFrame; iPureIntro; by apply (getattr_entry f xs w out t).
  Qed.

  (* A binding assembled from the component protocols can replace
     the operational body at this interface. Implementations with
     direct optional probes must agree with the selected action. *)
  Theorem getattr_components valid read optional retain wrong :
    (∀ f xs w, resolve m f xs w = tag -> BuiltinAttribute.inputs valid w xs) ->
    BuiltinAttribute.checks model runtime hold valid arity read optional retain wrong -∗
    body_spec m runtime hold tag (BuiltinAttribute.entry read optional retain wrong).
  Proof.
    intros Hvalid. iApply BuiltinAttribute.selected; first exact Hvalid.
    intros f xs w r t _. by apply (getattr_entry f xs w r t).
  Qed.
End Contract.
