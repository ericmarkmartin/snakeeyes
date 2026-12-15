From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Number SequenceStorage DictStorage
  Mutation HashProbe TableLookup SetInsertion SetStorage LinearSet LinearSearch.
From SnakeEyes.Iris Require Import Contract Effects Ownership GraphHandles Loan Publication
  HashProbe Mutation TableLookup DictStorageRead SetInsertion SetState.

Section Query.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id),
            !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ ζ δ : gname.
  Variable target exc : Id.
  Local Notation state := (set_world Id).
  Local Notation hold := (root γ).
  Implicit Types (w : state) (x key : Id).
  Context {maximum : Z}.
  Variable common : hash_value maximum.
  Variable negative : Id.
  Local Notation hash := (hash_value maximum).
  Local Notation m := (probes common negative).
  Local Notation impl := (model common target negative exc).
  Local Notation good := (valid common target).
  Local Notation family := (table_family impl SetTable).
  Local Notation runtime := (set_runtime γ η κ ζ δ target exc).
  Local Notation receive := (graph_handle γ).
  Local Notation read := (read_set γ η κ ζ).
  Local Notation project := (SetState.read_current γ η κ ζ δ target exc).

  Definition row_result w (a : Id * Id * hash) : api_result (option (Id * Id)) Id :=
    Returned (found a.1.2 (choice common w a.1.1 a.1.2 a.2)).
  Definition slot_result w (a : Id * Id * hash) : api_result (option set_slot) Id :=
    Returned (choice common w a.1.1 a.1.2 a.2).
  Definition read_row := read row_result.
  Definition read_slot := read slot_result.

  Lemma hash_correct :
    ⊢ unary_spec runtime receive (compute_hash m) (hash_key common).
  Proof. iIntros "!>" (key y w) "Hk Hw". iExists w. by iFrame. Qed.

  Lemma stable (V : state -> Id -> Prop) : hash_safe m V.
  Proof. intros w x key h mid Hvalid [Hhash Hmid]. by subst. Qed.

  Lemma read_row_correct :
    ⊢ known_spec m SetTable runtime hold family read_row.
  Proof.
    iIntros "!>" (x key h w [_ Hgood]) "Hx Hk Hw".
    iApply (project _ _ _ _ _ with "Hw"). iIntros "Hw". iExists w. iFrame.
    iPureIntro. by apply (known_at _ target negative _ _ _ _ Hgood).
  Qed.

  Lemma read_slot_correct :
    ⊢ SetInsertion.search_spec m runtime hold good read_slot.
  Proof.
    iIntros "!>" ([[x key] h] w Hgood) "Hrefs Hw".
    iApply (project _ _ _ _ _ with "Hw"). iIntros "Hw". iExists w. iFrame.
    iPureIntro. by apply (choose_at common target negative w x key h Hgood).
  Qed.

  Definition query := lookup_binding (hash_key common) read_row.
  Definition resident := project_binding query fst.
  Definition contains := loan_binding (pair_binding identity_binding identity_binding)
    (key_binding resident).

  Lemma query_correct : ⊢ lookup_spec m SetTable runtime hold family query.
  Proof.
    iApply (implement_lookup m SetTable runtime hold family _ _ (stable family) with "[] []").
    - iApply hash_correct.
    - iApply read_row_correct.
  Qed.

  Lemma resident_correct :
    ⊢ table_spec runtime hold family (resident_lookup m SetTable) resident.
  Proof.
    iApply (implement_projection m impl runtime hold SetTable fst with "[]").
    iApply query_correct.
  Qed.

  Lemma contains_correct :
    ⊢ key_spec runtime receive impl (ContainsKey SetTable) contains.
  Proof.
    iApply (export_key m impl runtime hold receive (ContainsKey SetTable) identity_binding
      (key_binding resident) with "[] []").
    - iApply logical_loan.
    - iApply (implement_contains m impl runtime hold SetTable with "[]").
      iApply resident_correct.
  Qed.
End Query.
