From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Attributes Result Length Methods Integral
  LengthConversion MethodIndex.
From SnakeEyes.Iris Require Import Ownership Contract Size Attributes Methods MethodTruth.

Section KnownInteger.
  Context `{Countable Id, !objectsG Σ Id}.
  Context {W E Slot Handle : Type}.
  Variable model : method_model W Id Slot E.
  Variable protocol : index_protocol W Id E.
  Variable maximum : Z.
  Variable fault : length_fault -> W -> E -> W -> Prop.
  Variable missing : Id -> W -> E -> W -> Prop.
  Variable γ : object_names.
  Variable ex : E -> Id.
  Variable rest : W -> option E -> iProp Σ.
  Variable receiver : Handle -> Id -> iProp Σ.
  Local Notation attrs := (method_attrs model).
  Local Notation ints := (numbers protocol).
  Local Notation drop := (release_index protocol).
  Local Notation convert := (method_conversion model protocol maximum fault).
  Let runtime := graph_runtime (graph attrs) γ ex rest.

  (* A known function body returns an integer. No separate premise
     about the behavior of the entire length converter is needed. *)
  Lemma run_integer_length entry p x w q r d c f value n :
    attributes c !! length_name = Some f ->
    direct_plan model w f x = Some FunctionDescriptor ->
    (forall out mid, call_function model f [x] w out mid -> out = Returned value /\ mid = w) ->
    (forall after, drop_target model (Target f (Some x)) None w after -> after = w) ->
    integer_payload ints w value = Some n -> (0 <= n <= maximum)%Z ->
    (forall after, drop value None w after -> after = w) ->
    generic_size_spec maximum (find_special attrs length_name) missing
      (method_length model maximum convert) runtime receiver entry -∗
    object_fact γ x q d -∗ object_fact γ (class_id d) r c -∗ receiver p x -∗ runtime w None -∗
    run entry p (λ out, (∃ result, ⌜out = Returned result /\ length_Z result = n⌝) ∗
      object_fact γ x q d ∗ object_fact γ (class_id d) r c ∗ receiver p x ∗ runtime w None)%I.
  Proof.
    iIntros (Hkey Hplan Hbody Htarget Hpayload Hbound Hdrop) "Hspec Hx Hc Hp Hw".
    destruct (length_fits _ _ Hbound) as (v & Hcase & Hvalue).
    have Hindex : forall out after,
        method_index model protocol value w out after -> out = Returned (value, n) /\ after = w.
    { intros out after. by apply (proj1 (integer_index _ _ _ _ _ _ _ Hpayload)). }
    have Hconvert := known_length_conversion maximum (method_index model protocol) drop fault
      value w value n w w v w Hindex Hdrop Hcase Hdrop.
    iPoseProof (run_function_length model maximum convert missing γ ex rest receiver
      entry p x w q r d c f value v Hkey Hplan Hbody Htarget Hconvert
      with "Hspec Hx Hc Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "(%He & $ & $ & $ & $)".
    iExists v. done.
  Qed.

  (* The owned method result and the fresh reference obtained by the
     integer fast path can be aliases. Releasing both restores exactly
     the original multiset, even when it contains further aliases. *)
  Lemma integer_alias_roundtrip w (roots : gmultiset Id) value n :
    integer_payload ints w value = Some n -> (0 <= n <= maximum)%Z ->
    drop value None w w ->
    let h := graph attrs w in
    let first := roots ⊎ {[+ value +]} in
    object_store γ h first -∗ root γ value ==∗
    object_store γ h roots ∗
    ⌜2 ≤ multiplicity value (first ⊎ {[+ value +]}) /\
      exists v, length_Z v = n /\ convert value w (Returned v) w⌝.
  Proof.
    iIntros (Hpayload Hbound Hdrop h first) "Hs Hv".
    iMod (root_duplicate with "Hs Hv") as "(Hs & Hv & Hcopy)".
    iDestruct (aliases_count with "Hs Hv Hcopy") as %Hcount.
    iMod (release_added with "Hs Hv") as "Hs".
    iMod (release_added with "Hs Hcopy") as "$".
    iModIntro. iPureIntro. split; first done.
    destruct (length_fits _ _ Hbound) as (v & Hcase & Hvalue).
    exists v. split; first done. apply convert_length_returned.
    exists value, n, w, w. split; last done.
    by apply (proj2 (integer_index _ _ _ _ _ _ _ Hpayload)).
  Qed.
End KnownInteger.
