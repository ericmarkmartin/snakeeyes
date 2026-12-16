From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs LongConversion LongInput
  LongText BufferExports BufferAccess BufferSnapshot LongBuffer.
From SnakeEyes.Iris Require Import Contract Effects Methods Publication Argument
  Loan RootedOperation LengthConversion BufferAccess Scratch BufferScope BufferSnapshot
  LongInput LongText Realization RealizeEffects.
Local Open Scope Z_scope.

Section Buffers.
  Context {Σ : gFunctors} {W O B K T E P N : Type}.
  Variable m : buffer_input W O B K T E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable integer : N -> Z -> Prop.
  Variable space cleared : P -> iProp Σ.
  Variable fields : P -> issued T O B -> iProp Σ.
  Variable ticket : T -> export_view O B -> iProp Σ.
  Local Notation result := (api_result O E).
  Local Notation operation := (rooted_operation runtime hold).
  Local Notation q := (decimal_parser m).
  Local Notation discard := (LongConversion.release (parser q)).

  Variable zero : N.
  Variable reserve : binding Σ unit P.
  Variable retire : binding Σ P unit.
  Variable get : binding Σ (O * P * N) (api_result (issued T O B) E).
  Variable close : binding Σ P unit.
  Variable refuse : binding Σ O E.
  Variable make : binding Σ text result.
  Variable drop : binding Σ O unit.

  Definition services :=
    (workspace space reserve ∗ disposal space retire ∗
      acquire_spec (access m) runtime (logical_handle hold) integer space fields ticket get ∗
      release_spec (access m) runtime cleared fields ticket close ∗
      BufferScope.report_spec (type_error m) runtime hold refuse ∗
      readable (image m) runtime fields ticket ∗ make_spec (codecs m) runtime hold make)%I.

  Local Notation request := (subject O * text)%type.
  Definition use_copy (checked : binding Σ request result) :=
    reindex_binding checked (λ a : O * text, (ByteString a.1, a.2)).

  Definition export_entry checked :=
    simple_entry zero get close refuse
      (snapshot_entry (image m) runtime make drop (use_copy checked)) reserve retire.

  Lemma implement_copy_parser checked :
    checked_spec q runtime hold checked -∗
    use_spec (parse_copy m) runtime hold hold (use_copy checked).
  Proof.
    iIntros "#Hcheck !>" ([tmp data] w) "Htmp Hw".
    iApply ("Hcheck" $! (ByteString tmp) data with "Htmp [] Hw"). done.
  Qed.

  Theorem implement_export checked :
    integer zero 0 -> (forall p, cleared p -∗ space p) ->
    services -∗ drop_value_spec runtime hold discard drop -∗ checked_spec q runtime hold checked -∗
    operation (from_export m) (export_entry checked).
  Proof.
    iIntros (Hz Hcleared) "(Hr & Hd & Hg & Hclose & Hrefuse & Hread & Hmake) #Hdrop #Hcheck".
    iApply (implement_simple (access m) (type_error m) (parse_view m) runtime hold hold
      integer space cleared fields ticket zero get close refuse _ reserve retire Hz Hcleared
      with "Hr Hd Hg Hclose Hrefuse").
    iApply (implement_snapshot (codecs m) (image m) discard (parse_copy m) runtime hold hold
      fields ticket make drop (use_copy checked) with "Hread Hmake [] Hdrop").
    by iApply (implement_copy_parser with "Hcheck").
  Qed.

  Lemma realize_export checked :
    realizable reserve -> realizable retire -> realizable get -> realizable close ->
    realizable refuse -> realizable make -> realizable drop -> realizable checked ->
    realizable (export_entry checked).
  Proof.
    intros Hr Hd Hg Hc Hf Hmake Hdrop Hcheck.
    apply realize_simple; try done. apply realize_snapshot; try done.
    by apply realize_reindex.
  Qed.

  Variable select : W -> O -> surface.
  Variable make_text : O -> text -> effect W O E.
  Local Notation decoder := (from_buffers m select make_text).
  Variable retain : binding Σ O result.
  Variable allocate : binding Σ (O * text) result.
  Variable read : binding Σ text (result * option nat).
  Variable report : binding Σ (O * diagnostic O) result.
  Local Notation checked := (checked_entry read drop report).

  (* One checked parser serves both direct inputs and the private copy
     of an exported view. All of these paths recover the source loan. *)
  Definition input_entry :=
    decimal_entry decoder runtime retain allocate checked (export_entry checked).

  Theorem implement_input :
    integer zero 0 -> (forall p, cleared p -∗ space p) ->
    services -∗ drop_value_spec runtime hold discard drop -∗
    operation succeed retain -∗ allocate_spec decoder runtime hold allocate -∗
    parse_spec q runtime hold read -∗ LongInput.report_spec q runtime hold report -∗
    operation (read_decimal decoder) input_entry.
  Proof.
    iIntros (Hz Hspace) "Hservices #Hdrop Hretain Halloc Hread Hreport".
    iPoseProof (implement_checked q runtime hold read drop report
      with "Hread Hdrop Hreport") as "#Hchecked".
    iApply (implement_decimal decoder runtime hold retain allocate checked (export_entry checked)
      with "Hretain Halloc Hchecked").
    by iApply (implement_export checked Hz Hspace with "Hservices Hdrop Hchecked").
  Qed.

  Theorem realize_input :
    realizable reserve -> realizable retire -> realizable get -> realizable close ->
    realizable refuse -> realizable make -> realizable drop ->
    realizable retain -> realizable allocate -> realizable read -> realizable report ->
    realizable input_entry.
  Proof.
    intros Hr Hd Hg Hc Hf Hmake Hdrop Hretain Halloc Hread Hreport.
    apply realize_decimal; try done.
    - by apply realize_checked.
    - apply realize_export; try done. by apply realize_checked.
  Qed.
End Buffers.
