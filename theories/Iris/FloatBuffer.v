From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text DecimalSurface Floating
  DoubleConversion FloatInput FloatText BufferExports BufferAccess BufferKeep FloatBuffer.
From SnakeEyes.Iris Require Import Contract Effects RootedOperation LengthConversion
  DecimalSurface FloatInput FloatText BufferKeep Realization.
Local Open Scope Z_scope.

Section Input.
  Context {Σ : gFunctors} {W O E D R B K T P N : Type}.
  Variable m : export_input W O E D R B K T.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable integer : N -> Z -> Prop.
  Variable space cleared : P -> iProp Σ.
  Variable fields : P -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Local Notation q := (parser m).
  Local Notation result := (api_result O E).
  Local Notation operation := (rooted_operation runtime hold).

  Variable zero : N.
  Variable reserve : binding Σ unit P.
  Variable retire : binding Σ P unit.
  Variable get : binding Σ (O * P * N) (api_result (issued T O B) E).
  Variable close : binding Σ P unit.
  Variable refuse_entry : binding Σ O E.
  Variable make : binding Σ text result.
  Variable drop : binding Σ O unit.

  Definition services := BufferKeep.services (access m) (codecs m) (image m) (refuse m)
    runtime hold integer space cleared fields ticket reserve retire get close refuse_entry make.

  Definition export_entry (checked : binding Σ (O * text) result) :=
    copy_binding (image m) runtime zero reserve retire get close refuse_entry make drop checked.

  Theorem implement_export checked :
    integer zero 0 -> (forall p, cleared p -∗ space p) ->
    services -∗ drop_value_spec runtime hold (release m) drop -∗
    bytes_spec q runtime hold checked -∗ operation (export_float m) (export_entry checked).
  Proof.
    exact (implement_copy_binding (access m) (codecs m) (image m) (refuse m)
      (release m) (float_bytes q) runtime hold hold integer space cleared fields ticket
      zero reserve retire get close refuse_entry make drop checked).
  Qed.

  Lemma realize_export checked :
    realizable reserve -> realizable retire -> realizable get -> realizable close ->
    realizable refuse_entry -> realizable make -> realizable drop -> realizable checked ->
    realizable (export_entry checked).
  Proof.
    exact (realize_copy_binding (image m) runtime zero reserve retire get close refuse_entry
      make drop checked).
  Qed.

  Variable select : W -> O -> surface.
  Variable prepare : O -> text -> effect W O E.
  Local Notation decoder := (from_exports m select prepare).
  Variable retain : binding Σ O result.
  Variable allocate : binding Σ (O * text) result.
  Variable scratch : nat -> R -> iProp Σ.
  Variable read : binding Σ text (api_result D E * nat).
  Variable box : binding Σ D result.
  Variable report : binding Σ O E.
  Variable malloc : binding Σ nat (api_result R E).
  Variable free : binding Σ R unit.
  Local Notation checked := (bytes_entry read box report malloc free).

  Definition parse_entry :=
    input_entry decoder runtime retain allocate checked drop (export_entry checked).

  (* Every input family uses the same scalar reader. Only the descriptor
     and the active export ticket belong to the buffer-specific path. *)
  Theorem implement_parse :
    integer zero 0 -> (forall p, cleared p -∗ space p) ->
    services -∗ drop_value_spec runtime hold (release m) drop -∗
    operation succeed retain -∗ ascii_spec runtime hold prepare allocate -∗
    backend_spec q runtime read -∗ box_spec q runtime hold box -∗
    report_spec q runtime hold report -∗ reserve_spec q runtime scratch malloc -∗
    retire_spec q runtime scratch free -∗
    operation (read_float decoder) parse_entry.
  Proof.
    iIntros (Hz Hspace) "Hservices #Hdrop Hretain Hallocate Hread Hbox Hreport Hmalloc Hfree".
    iPoseProof (implement_bytes q runtime hold scratch read box report malloc free
      with "Hread Hbox Hreport Hmalloc Hfree") as "#Hchecked".
    iApply (implement_input decoder runtime hold retain allocate checked drop (export_entry checked)
      with "Hretain Hallocate Hchecked Hdrop").
    by iApply (implement_export checked Hz Hspace with "Hservices Hdrop Hchecked").
  Qed.

  Theorem realize_parse :
    realizable reserve -> realizable retire -> realizable get -> realizable close ->
    realizable refuse_entry -> realizable make -> realizable drop ->
    realizable retain -> realizable allocate -> realizable read -> realizable box ->
    realizable report -> realizable malloc -> realizable free -> realizable parse_entry.
  Proof.
    intros Hr Hd Hg Hc Hf Hm Hdrop Hretain Ha Hread Hb Hreport Hmalloc Hfree.
    have Hworker := realize_bytes read box report malloc free Hread Hb Hreport Hmalloc Hfree.
    apply realize_input; try done. by apply realize_export.
  Qed.
End Input.
