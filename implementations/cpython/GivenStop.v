From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import TypeCode Subtype SubtypeFamilies GivenFields
  GivenClass NextError NextHelpers.

Section Stop.
  Context `{!refinedcG Σ}.
  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable exception_type : W -> E -> loc.
  Variable is_stop : E -> bool.
  Variable env : next_symbols.
  Variable lib : support_symbols.
  Variable test : given_symbols.
  Variable sub : subtype_symbols.

  Local Notation stop := (next_stop_type env).

  Definition stop_entries : iProp Σ :=
    (fntbl_entry (support_given lib) (given_body test (support_given lib)) ∗
     given_checks test ∗ subtype_helpers sub ∗
     fntbl_entry (given_subtype test) (impl_PyType_IsSubtype (mro_fn sub)))%I.

  (* Both arguments are classes. The current class is not an exception
     instance and the single target is not a tuple. The subtype test
     reads the actual MRO or falls back to the tp_base chain. *)
  Definition stop_fields : iProp Σ :=
    (□ ∀ w e, let R := runtime w (Some e) in
      let p := exception_type w e in
      header_bit R p 30 false ∗ exception_class R p ∗
      header_bit R stop 26 false ∗ exception_class R stop ∗
      subtype_access (object_type_addr sub) p stop (is_stop e) R)%I.

  Lemma wp_given_stop :
    stop_entries -∗ stop_fields -∗ given_stop runtime exception_type is_stop env lib.
  Proof.
    iIntros "(#Hfn & #Hchecks & #Hhelpers & #Hsub) #Hfields !>" (w e).
    iDestruct ("Hfields" $! w e) as "(#Hbit & #Hclass & #Htuple & #Hstop & #Haccess)".
    iPoseProof (read_subtype_from_heap with "Hhelpers Hsub Haccess") as "#Hread".
    iApply (read_given_one _ _ _ _ _ false with "Hfn Hchecks [] Hclass Htuple Hstop Hread").
    by iFrame "#".
  Qed.
End Stop.
