From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text DecimalChars LongInput LongText.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods RootedOperation
  Loan Realization RealizeEffects LongInput.
From SnakeEyes.Iris Require Export DecimalSurface.

Section Selection.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable m : text_input W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation result := (api_result O E).
  Local Notation call := (binding Σ O result).
  Local Notation operation := (rooted_operation runtime hold).
  Variable retain : call.
  Variable allocate : binding Σ (O * text) result.
  Variable checked : binding Σ (subject O * text) result.
  Variable buffer : call.

  Definition allocate_spec := ascii_spec runtime hold (make_ascii m) allocate.
  Local Notation prepared := (prepared_entry retain allocate).

  Definition characters_entry ascii s :=
    dependent_binding (λ x, chain_binding (prepared ascii s)
      (reindex_binding checked (λ tmp, (Transformed x tmp,digits ascii s)))).

  Definition surface_entry k :=
    match k with
    | Characters ascii s => characters_entry ascii s
    | Binary data => reindex_binding checked (λ x, (ByteString x,data))
    | Exporter => buffer
    end.

  Definition decimal_entry := dispatch_entry runtime (view m) surface_entry.

  Lemma prepare_spec ascii s :
    operation succeed retain -∗ allocate_spec -∗
    operation (λ x, prepare m x ascii s) (prepared ascii s).
  Proof. apply implement_ascii. Qed.

  Lemma implement_characters ascii s :
    operation succeed retain -∗ allocate_spec -∗
    checked_spec (reader m) runtime hold checked -∗
    operation (λ x, parse_surface m x (Characters ascii s)) (characters_entry ascii s).
  Proof.
    iIntros "#Hretain #Hmake #Hread !>" (x w) "Hx Hw".
    iPoseProof (prepare_spec ascii s with "Hretain Hmake") as "#Hprepare".
    iApply (run_chain runtime (prepared ascii s)
      (reindex_binding checked (λ tmp, (Transformed x tmp,digits ascii s))) x
      (prepare m x ascii s) (λ tmp, whole (reader m) (Transformed x tmp) (digits ascii s))
      w _ _ with "(Hprepare Hx Hw)").
    - by iIntros (e mid _) "$".
    - iIntros (tmp mid _) "[Hx Htmp] Hw".
      by iApply ("Hread" $! (Transformed x tmp) (digits ascii s) with "Hx Htmp Hw").
  Qed.

  Theorem implement_decimal :
    operation succeed retain -∗ allocate_spec -∗
    checked_spec (reader m) runtime hold checked -∗ operation (exported m) buffer -∗
    operation (read_decimal m) decimal_entry.
  Proof.
    iIntros "#Hretain #Hmake #Hread #Hbuffer".
    iApply (implement_dispatch runtime hold (view m) surface_entry (parse_surface m)).
    iIntros ([ascii data|data|]).
    - by iApply (implement_characters with "Hretain Hmake Hread").
    - iIntros "!>" (x w) "Hx Hw". iApply ("Hread" $! (ByteString x) data with "Hx [] Hw"). done.
    - done.
  Qed.

  Lemma realize_decimal :
    realizable retain -> realizable allocate -> realizable checked -> realizable buffer ->
    realizable decimal_entry.
  Proof.
    intros Hr Ha Hc Hb. apply realize_dispatch. intros [ascii data|data|].
    - iIntros (x Φ) "H".
      by iApply (realize_chain _ _ (realize_prepared retain allocate ascii data Hr Ha)
        (realize_reindex checked (λ tmp, (Transformed x tmp,digits ascii data)) Hc) x Φ with "H").
    - by apply realize_reindex.
    - done.
  Qed.
End Selection.
