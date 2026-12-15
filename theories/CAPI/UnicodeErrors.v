From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Ssize Text UnicodeErrors.
From SnakeEyes.Iris Require Import Contract Effects.
Require SnakeEyes.Iris.UnicodeErrors.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Ssize Binding ObjectCall
  Reference Status CString.

Definition pair_call api (a : loc * loc) := call_pair api a.1 a.2.
Definition create_call (api : loc) (a : loc * loc * val * val * val * loc) :=
  let '(p,q,size,lo,hi,r) := a in
  Call (Val api) [Val p; Val q; Val size; Val lo; Val hi; Val r].

Section UnicodeErrors.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : unicode_error_model W O E (max_int ssize_t).
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.

  Definition get_attr_spec kind attr api :=
    Iris.UnicodeErrors.get_attr_spec model runtime receiver kind attr
      (object_binding owned_ref (call_ptr api)).

  Definition get_entry api : binding Σ (loc * loc) (api_result Z E) :=
    int_binding (λ _ : Z, 0) (pair_call api).

  Definition set_entry api : binding Σ (loc * val) val :=
    projected_binding (λ a : loc * val, call_index api a.1 a.2) id.

  Definition zero v := val_to_Z v i32 = Some 0.

  (* The status reports failure independently of the position, which can
     be -1. On failure the caller retains even the original slot contents. *)
  Definition position_post kind side x e p slot old w v : iProp Σ :=
    (receiver p x ∗ ∃ out after, ⌜get_position model kind side w e out after⌝ ∗
      int_result runtime (λ _ : Z, 0) out after v ∗
      match out with
      | Returned n => ∃ data, ⌜val_to_Z data ssize_t = Some n⌝ ∗ slot ↦ data
      | Raised _ => slot ↦ old
      end)%I.

  Definition get_position_spec kind side (api : loc) : iProp Σ :=
    (□ ∀ p slot old x e w, ⌜error_instance model kind w x e⌝ -∗
      ⌜has_layout_loc slot (it_layout ssize_t)⌝ -∗ ⌜has_layout_val old (it_layout ssize_t)⌝ -∗
      receiver p x -∗ slot ↦ old -∗ runtime w None -∗
      WP call_pair api p slot {{ position_post kind side x e p slot old w }})%I.

  Definition set_position_spec kind side api :=
    Iris.UnicodeErrors.set_position_spec model runtime receiver index_value zero kind side
      (set_entry api).

  Definition set_reason_spec kind api :=
    Iris.UnicodeErrors.set_reason_spec model runtime receiver cstring kind
      (int_binding status_code (pair_call api)).

  (* Only the object buffer is sized. Encoding and reason are terminated
     UTF-8 inputs. Start and end are independent signed values. *)
  Definition create_spec api :=
    Iris.UnicodeErrors.create_spec model runtime index_value cstring byte_buffer
      (object_binding owned_ref (create_call api)).

  Theorem get_position_spec_equiv kind side api :
    get_position_spec kind side api ⊣⊢
    Iris.UnicodeErrors.get_position_spec model runtime receiver output kind side (get_entry api).
  Proof.
    iSplit.
    - iIntros "#Hapi !>" (p slot old x e w Hx) "Hp [%Hlayout Ha] Hw".
      destruct Hlayout as [Hold Hslot].
      iPoseProof ("Hapi" $! p slot old x e w with "[//] [//] [//] Hp Ha Hw") as "H".
      iApply (wp_wand with "H"). iIntros (v) "[Hp H]".
      iDestruct "H" as (out after Hout) "[Hcode Ha]".
      iEval (rewrite int_result_equiv) in "Hcode". iDestruct "Hcode" as "[Hcode Hw]".
      iExists out. iFrame "Hcode". iExists after. iFrame "Hp Hw". iSplit; first done.
      destruct out; last by iFrame.
      iDestruct "Ha" as (bytes Hb) "Ha". iExists bytes. by iFrame.
    - iIntros "#Hapi !>" (p slot old x e w Hx Hslot Hold) "Hp Ha Hw".
      iPoseProof ("Hapi" $! p slot old x e w with "[//] Hp [Ha] Hw") as "H"; first by iFrame.
      iApply (wp_wand with "H"). iIntros (v) "H".
      iDestruct "H" as (out Hv after Hout) "[[$ Ha] Hw]".
      iExists out, after. rewrite int_result_equiv. iFrame "Hw". iSplit; first done.
      iSplit; first done. destruct out; last by iDestruct "Ha" as "[_ $]".
      iDestruct "Ha" as (bytes [_ Hb]) "Ha". iExists bytes. by iFrame.
  Qed.

  Lemma wp_bad_input_call kind side get p slot old x e w why :
    error_instance model kind w x e -> read_member model kind Input w e = Raised why ->
    has_layout_loc slot (it_layout ssize_t) -> has_layout_val old (it_layout ssize_t) ->
    get_position_spec kind side get -∗ receiver p x -∗ slot ↦ old -∗ runtime w None -∗
    WP call_pair get p slot {{ v, receiver p x ∗ slot ↦ old ∗ ⌜val_to_Z v i32 = Some (-1)⌝ ∗
      ∃ ex after, ⌜attr_failure model Input why w ex after⌝ ∗ runtime after (Some ex) }}.
  Proof.
    iIntros (Hx Hbad Hslot Hold) "Hget Hp Ha Hw".
    iEval (rewrite get_position_spec_equiv) in "Hget".
    iPoseProof (Iris.UnicodeErrors.run_bad_input model runtime receiver output kind side
      (get_entry get) p slot old x e w why Hx Hbad with "Hget Hp [Ha] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv) "($ & [_ $] & H)".
    iDestruct "H" as (ex after [-> Herr]) "Hw". iSplit; first done.
    iExists ex, after. by iFrame.
  Qed.

  Lemma wp_roundtrip_calls kind side put get p i slot old x e n w obj data :
    error_instance model kind w x e ->
    read_member model kind Input w e = Returned (obj,data) ->
    val_to_Z i ssize_t = Some (ssize_value n) ->
    has_layout_loc slot (it_layout ssize_t) -> has_layout_val old (it_layout ssize_t) ->
    set_position_spec kind side put -∗ get_position_spec kind side get -∗
    receiver p x -∗ slot ↦ old -∗ runtime w None -∗
    WP call_index put p i {{ _, WP call_pair get p slot {{ v, receiver p x ∗
      ⌜val_to_Z v i32 = Some 0⌝ ∗ ∃ after result,
        ⌜set_position model kind side x e n w after⌝ ∗
        ⌜val_to_Z result ssize_t = Some (clip side (character_count data) (ssize_value n))⌝ ∗
        slot ↦ result ∗ runtime after None }} }}.
  Proof.
    iIntros (Hx Hobj Hi Hslot Hold) "Hput Hget Hp Ha Hw".
    iEval (rewrite get_position_spec_equiv) in "Hget".
    iPoseProof (Iris.UnicodeErrors.run_roundtrip model runtime receiver output index_value
      zero kind side (set_entry put) (get_entry get) p i slot old x e n w obj data
      Hx Hobj Hi with "Hput Hget Hp [Ha] Hw") as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (ignored) "[_ H]".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out Hv ->) "($ & Hout & H)".
    iDestruct "Hout" as (result [_ Hresult]) "Ha". iDestruct "H" as (after Hset) "Hw".
    iSplit; first done. iExists after, result. by iFrame.
  Qed.
End UnicodeErrors.
