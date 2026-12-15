From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls VectorArguments VectorCall.
From SnakeEyes.Iris Require Import Contract VectorCall.
From SnakeEyes.CAPI Require Import Ternary Binding ObjectCall Reference VectorCount VectorArray.

(* The last two fields are proofs' bookkeeping. The C entry point sees
   only the callable or name, the values pointer, nargsf and kwnames. *)
Record vector_frame := VectorFrame {
  values_pointer : loc;
  nargsf : val;
  names_pointer : loc;
  read_share : Qp;
  saved_pointer : option loc
}.

Definition invoke_vector (api : loc) (arg : loc * vector_frame) : expr :=
  Call (Val api) [Val arg.1; Val (values_pointer arg.2); Val (nargsf arg.2);
                  Val (names_pointer arg.2)].

Definition framed_count (fr : vector_frame) n :=
  n < offset_bit ∧
  val_to_Z (nargsf fr) size_t = Some (encode_count n (bool_decide (is_Some (saved_pointer fr)))).

Section Binding.
  Context {W Key Slot E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.

  Definition arguments kind fr names (a : vector_args Id) : iProp Σ :=
    (⌜framed_count fr (Z.of_nat (positional_count a)) ∧ (read_share fr ≤ 1)%Qp⌝ ∗
     live_argument receiver (names_pointer fr) names ∗
     ([∗ list] x ∈ vector_values a, live_argument receiver (address x) (Some x)) ∗
     cells kind (values_pointer fr) (read_share fr) (saved_pointer fr)
       (address <$> vector_values a))%I.

  Definition vector_api kind api :=
    vector_spec m runtime receiver arguments kind (object_binding owned (invoke_vector api)).

  Definition packed_api (api : loc) :=
    packed_spec (calls m) runtime receiver (live_argument receiver)
      (object_binding owned (λ a : loc * loc * loc, call_three api a.1.1 (val_of_loc a.1.2) a.2)).

  Lemma wp_count_parameters count kind fr names a :
    nargs_api count -∗ arguments kind fr names a -∗
    WP Call (Val count) [Val (nargsf fr)] {{ r,
      ⌜val_to_Z r ssize_t = Some (Z.of_nat (positional_count a))⌝ ∗ arguments kind fr names a }}.
  Proof.
    iIntros "#Hcount Hargs". iDestruct "Hargs" as "(%Hargs & Hnames & Hrefs & Hcells)".
    destruct Hargs as [[Hlt Hv] Hq].
    iPoseProof ("Hcount" $! (nargsf fr) _ with "[]") as "H"; first by iPureIntro; exact Hv.
    iApply (wp_wand with "H"). iIntros (r Hr).
    rewrite (proj1 (count_inverse (Z.of_nat (positional_count a)) (bool_decide (is_Some (saved_pointer fr))) ltac:(lia))) in Hr.
    rewrite /arguments /framed_count. by iFrame.
  Qed.
End Binding.
