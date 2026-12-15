From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Methods MethodIteration MethodItems.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods MethodInvocation
  OperatorPhase LengthConversion ItemCalls MethodChange.

Section Box.
  Context {Σ : gFunctors} {W Id E X : Type}.
  Variable protocol : item_methods W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable receiver : X -> iProp Σ.
  Local Notation result := (api_result Id E).
  Local Notation refs := (success_refs hold).
  Local Notation release := (release_subscript protocol).

  Definition box_spec (box : binding Σ Z result) : iProp Σ :=
    (□ ∀ i w, runtime w None -∗ run_effect runtime box i
      (box_subscript protocol i) w (λ out _, refs out))%I.

  Definition boxed_binding (box : binding Σ Z result) (call : binding Σ (X * Id) result)
      (drop : binding Σ Id unit) : binding Σ (X * Z) result :=
    dependent_binding (λ a : X * Z, chain_binding (reindex_binding box snd)
      (cleanup_binding (reindex_binding call (λ k, (a.1,k))) drop)).

  Lemma implement_boxed action box call drop :
    box_spec box -∗ item_call_spec runtime receiver hold hold action call -∗
    drop_value_spec runtime hold release drop -∗
    item_call_spec runtime receiver no_loan hold (boxed_call protocol action)
      (boxed_binding box call drop).
  Proof.
    iIntros "#Hbox #Hcall #Hdrop !>" (x i w) "Hx _ Hw".
    iApply (run_chain runtime (reindex_binding box snd)
      (cleanup_binding (reindex_binding call (λ k, (x,k))) drop)
      (x,i) (box_subscript protocol i) (λ k, cleanup release k (action x k)) w
      (λ out _, receiver x ∗ refs out)%I with "[Hx Hw] []").
    - iApply (run_effect_frame runtime box i (box_subscript protocol i) w
        (λ out _, refs out) with "Hx (Hbox Hw)").
    - iIntros (e mid _) "[Hx _]". by iFrame.
    - iIntros (key mid _) "[Hx Hk] Hw".
      iApply (run_cleanup runtime (reindex_binding call (λ k, (x,k))) drop key
        (action x key) release mid (λ out _, receiver x ∗ hold key ∗ refs out)%I
        with "(Hcall Hx Hk Hw)").
      iIntros (out next _) "(Hx & Hk & Hv) Hw".
      iApply (run_wand drop with "(Hdrop Hk Hw)"). iIntros (u) "H".
      iDestruct "H" as (after Hrelease) "Hw". iExists after. by iFrame.
  Qed.

  Definition discard_binding := @discard_call_binding Σ Id E.

  Lemma implement_discard {K : Type} (key : K -> iProp Σ) action call drop :
    item_call_spec runtime receiver key hold action call -∗
    drop_value_spec runtime hold release drop -∗
    item_call_spec runtime receiver key no_loan
      (λ x k, chain (action x k) (discard_item protocol))
      (chain_binding call (discard_binding drop)).
  Proof. apply implement_discard_call. Qed.
End Box.

Section Methods.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E : Type}.
  Variable methods : method_model W Id Slot E.
  Variable protocol : item_methods W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation result := (api_result Id E).
  Local Notation direct key := (invocation_spec runtime hold (item_method methods protocol key)).
  Local Notation method := (binding Σ (Id * list Id) result).
  Local Notation fetch := (mapping_fetch methods protocol).
  Local Notation change := (mapping_change methods protocol).
  Local Notation update := (mapping_update methods protocol).
  Local Notation release := (release_subscript protocol).
  Local Notation pair := (Id * option Id)%type.
  Local Notation writer := (writing hold).

  Definition fetch_binding (get : method) : binding Σ (Id * Id) result :=
    reindex_binding get (λ a, (a.1,[a.2])).

  Lemma implement_mapping_fetch get :
    direct getitem_name get -∗ item_call_spec runtime hold hold hold fetch (fetch_binding get).
  Proof.
    iIntros "#H !>" (x k w) "Hx Hk Hw".
    iPoseProof ("H" $! x [k] w with "Hx [Hk] Hw") as "Hcall"; first by iFrame.
    iApply (run_effect_wand with "Hcall"). iIntros (out after _) "(Hx & [Hk _] & Hv)". by iFrame.
  Qed.

  Definition change_binding := @change_call_binding Σ Id E.

  Lemma implement_mapping_change set delete :
    direct setitem_name set -∗ direct delitem_name delete -∗
    item_call_spec runtime writer hold hold (λ a, change a.2 a.1) (change_binding set delete).
  Proof. apply implement_change_call. Qed.

  Lemma implement_mapping_update set delete drop :
    direct setitem_name set -∗ direct delitem_name delete -∗
    drop_value_spec runtime hold release drop -∗
    item_call_spec runtime writer hold no_loan (λ a, update a.2 a.1)
      (chain_binding (change_binding set delete) (discard_binding drop)).
  Proof. apply implement_change_status. Qed.

  Lemma implement_sequence_fetch box get drop :
    box_spec protocol runtime hold box -∗ direct getitem_name get -∗
    drop_value_spec runtime hold release drop -∗
    item_call_spec runtime hold no_loan hold (sequence_fetch methods protocol)
      (boxed_binding box (fetch_binding get) drop).
  Proof.
    iIntros "#Hbox #Hget #Hdrop".
    iApply (implement_boxed protocol runtime hold hold fetch _ _ _ with "Hbox [] Hdrop").
    by iApply (implement_mapping_fetch with "Hget").
  Qed.

  Lemma implement_sequence_update box set delete drop :
    box_spec protocol runtime hold box -∗ direct setitem_name set -∗ direct delitem_name delete -∗
    drop_value_spec runtime hold release drop -∗
    item_call_spec runtime writer no_loan no_loan
      (λ a, sequence_update methods protocol a.2 a.1)
      (chain_binding (boxed_binding box (change_binding set delete) drop)
        (discard_binding drop)).
  Proof.
    iIntros "#Hbox #Hset #Hdelete #Hdrop".
    iApply (implement_discard protocol runtime hold writer no_loan
      (boxed_call protocol (λ a : pair, change a.2 a.1)) _ drop with "[] Hdrop").
    iApply (implement_boxed protocol runtime hold writer (λ a, change a.2 a.1)
      _ _ _ with "Hbox [] Hdrop").
    by iApply (implement_mapping_change with "Hset Hdelete").
  Qed.
End Methods.
