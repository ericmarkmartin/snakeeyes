From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Methods VectorArguments VectorCall.
From SnakeEyes.CAPI Require Import Reference VectorCall.
From SnakeEyes.CPython Require Import VectorComparison VectorMethodArgs VectorMethod.

Section Stable.
  Context {W Key S E : Type} `{Countable Id}.
  Variable m : vector_model W Id Key S E.

  (* Restricted to an actual keyword tuple surviving the lookup. The
     tuple still contains those keys, and each still denotes its old
     string. No restriction on unrelated objects in the new heap. *)
  Definition vm_names_stable :=
    forall w name tuple x a callable unbound mid,
      ready m MethodEntry w name (Some tuple) (vm_input x a) ->
      lookup_method m x name w (Returned (callable, unbound)) mid ->
      live (heap_of m mid) tuple ->
      names_tuple (heap_of m mid) (Some tuple) a /\
        (name_key m mid <$> vector_keys a) = (name_key m w <$> vector_keys a).

  Lemma vm_ready_after_lookup w name names x a callable unbound mid :
    vm_names_stable ->
    ready m MethodEntry w name names (vm_input x a) ->
    lookup_method m x name w (Returned (callable, unbound)) mid ->
    Forall (live (heap_of m mid)) (vector_values (vm_input x a)) ->
    (match names with Some tuple => live (heap_of m mid) tuple | None => True end) ->
    ready m FunctionEntry mid callable names (vm_arguments x a unbound).
  Proof.
    intros Hstable Hready Hlookup Hlive Hnames.
    have [Hx Htail] := proj1 (Forall_cons _ x (vector_values a)) Hlive.
    have [[_ [Htuple Hkeys]] _] := Hready.
    have Hvalid : valid_vector (name_key m mid) (heap_of m mid) names a.
    { split; first done. destruct names as [tuple|].
      - destruct (Hstable _ _ _ _ _ _ _ _ Hready Hlookup Hnames) as [Hnew Hsame].
        by rewrite Hsame.
      - split; first done. change (vector_keys a = []) in Htuple.
        rewrite Htuple /=. split; [apply not_elem_of_nil|constructor]. }
    split; last done. destruct unbound; last done.
    by apply (proj2 (valid_prepend _ _ _ a callable x)).
  Qed.

  Context `{!refinedcG Σ}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.

  Lemma vm_live_values values mid :
    vector_locations m runtime receiver address -∗
    ([∗ list] x ∈ values, live_argument receiver (address x) (Some x)) -∗
    runtime mid None -∗ ⌜Forall (live (heap_of m mid)) values⌝.
  Proof.
    iIntros "#Hloc Hargs Hw".
    iInduction values as [|y ys] "IH"; first by iPureIntro; constructor.
    iDestruct "Hargs" as "[[_ Hy] Hargs]".
    iDestruct ("Hloc" with "Hy Hw") as %(_ & _ & Hy).
    iDestruct ("IH" with "Hargs Hw") as %Hys. by iPureIntro; constructor.
  Qed.

  Lemma vm_stable_arguments :
    vm_names_stable -> vector_locations m runtime receiver address -∗
    vm_preserve m runtime receiver address.
  Proof.
    intros Hstable. iIntros "#Hloc !>" (fr name names x a w callable unbound mid Hready Hlookup)
      "(_ & Hnames & Hargs & _) Hw".
    iDestruct (vm_live_values with "Hloc Hargs Hw") as %Hlive.
    destruct names as [tuple|].
    - iDestruct "Hnames" as "[_ Htuple]".
      iDestruct ("Hloc" with "Htuple Hw") as %(_ & _ & Htuple).
      iPureIntro. by eapply vm_ready_after_lookup; eauto.
    - iPureIntro. by eapply vm_ready_after_lookup; eauto.
  Qed.
End Stable.
