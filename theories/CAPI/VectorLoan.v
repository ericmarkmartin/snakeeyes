From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects VectorArguments VectorCall.
From SnakeEyes.Iris Require Import Contract OperatorPhase Loan LoanList VectorArguments
  VectorCount VectorNames VectorKeys VectorExport.
From SnakeEyes.CAPI Require Import Reference VectorArray VectorCount VectorCall VectorRead.

(* Decode the count, obtain the optional tuple's elements, load exactly
   the resulting number of pointers and resolve their identities. Each
   step supplies a binding with its own representation obligations. *)
Section Decode.
  Context {W Key Slot E : Type} `{Countable Id, !refinedcG Σ}.
  Variable m : vector_model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable receiver : loc -> Id -> iProp Σ.
  Variable address : Id -> loc.
  Variable count : binding Σ val nat.
  Variable resolve : binding Σ loc Id.
  Variable optional : binding Σ loc (option Id).
  Variable keys : binding Σ (option Id) (list Id).
  Local Notation arg := (λ p x, live_argument receiver p (Some x)).
  Local Notation params := (arguments receiver address).
  Local Notation count_spec := (nargs_spec encoded_count count).
  Local Notation handle_spec := (loan_spec runtime receiver hold resolve).
  Local Notation optional_spec := (loan_spec runtime (live_argument receiver)
    (accepted_ref hold) optional).
  Local Notation keys_spec := (names_reader_spec runtime hold (heap_of m) keys).

  Lemma nonnull_loan : handle_spec -∗ loan_spec runtime arg hold resolve.
  Proof.
    iIntros "#H !>" (p x w) "[%Hp Hx] Hw".
    iApply (run_wand resolve with "(H Hx Hw)"). iIntros (actual) "(-> & Hx & Hclose & Hw)".
    iFrame. iSplit; first done. iIntros "Hx". iSplit; first done. by iApply "Hclose".
  Qed.

  Definition unpack_frame : binding Σ vector_frame (option Id * vector_args Id).
  Proof.
    refine {| run := λ fr Φ, run count (nargsf fr) (λ n,
      run optional (names_pointer fr) (λ names,
      run keys names (λ ks, run (read_array (n + length ks)) (values_pointer fr) (λ ps,
      run (list_binding resolve) ps (λ xs, match decode_vector n xs ks with
      | None => False%I
      | Some a => Φ (names,a)
      end))))) |}.
    iIntros (fr Φ Ψ) "H Hk".
    iApply (run_wand with "H"). iIntros (n) "H".
    iApply (run_wand with "H"). iIntros (names) "H".
    iApply (run_wand with "H"). iIntros (ks) "H".
    iApply (run_wand with "H"). iIntros (ps) "H".
    iApply (run_wand with "H"). iIntros (xs) "H".
    destruct (decode_vector n xs ks); last done. by iApply "Hk".
  Defined.

  Lemma value_count a :
    length (address <$> vector_values a) =
      (positional_count a + length (vector_keys a))%nat.
  Proof. by rewrite /vector_values /vector_keys length_fmap length_app !length_fmap. Qed.

  Lemma implement_frame kind :
    count_spec -∗ handle_spec -∗ optional_spec -∗ keys_spec -∗
    frame_loan_spec m runtime hold params kind unpack_frame.
  Proof.
    iIntros "#Hcount #Hresolve #Hoptional #Hkeys !>" (fr f names a w Hready)
      "(%Hcounts & Hnames & Hvalues & Hcells) Hw".
    destruct Hcounts as [Hcount Hshare].
    destruct Hready as [[_ [Htuple _]] _].
    iPoseProof ("Hcount" $! (nargsf fr) (positional_count a)
      (bool_decide (is_Some (saved_pointer fr))) with "[//]") as "Hlength".
    iApply (run_wand count with "Hlength"). iIntros (n) "->".
    iApply (run_wand optional with "(Hoptional Hnames Hw)").
    iIntros (nobj) "(-> & Hn & Hrestore & Hw)".
    iPoseProof ("Hkeys" $! names a w with "[//] Hn Hw") as "H".
    iApply (run_wand keys with "H"). iIntros (ks) "(-> & Hn & Hw)".
    iPoseProof (read_cells _ _ _ _ _ Hshare with "Hcells") as "H".
    iEval (rewrite value_count) in "H".
    iApply (run_wand with "H"). iIntros (ps) "[-> Hcells]".
    iPoseProof (nonnull_loan with "Hresolve") as "#Hnonnull".
    iPoseProof (loan_list resolve runtime arg hold address (vector_values a) w
      with "Hnonnull Hvalues Hw") as "H".
    iApply (run_wand (list_binding resolve) with "H").
    iIntros (xs) "(-> & Hxs & Hclose & Hw)". rewrite decode_flattened.
    iFrame "Hw". iSplit; first done. iSplitL "Hxs Hn"; first by iFrame.
    iIntros "[Hxs Hn]". iDestruct ("Hclose" with "Hxs") as "Hvalues".
    iDestruct ("Hrestore" with "Hn") as "Hnames". by iFrame.
  Qed.

End Decode.
