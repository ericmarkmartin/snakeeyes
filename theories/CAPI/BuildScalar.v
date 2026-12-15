From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Integral Text Codecs BuildScalar.
From SnakeEyes.Iris Require Import Contract BuildInput BuildScalar.
From SnakeEyes.CAPI Require Import Forward Reference CString BuildInput Vararg.
Require SnakeEyes.CAPI.VaList.
Local Open Scope list_scope.

(* Match va_arg in CPython 3.13.15 Python/modsupport.c. On this ABI
   Py_ssize_t and long are the same type. H reads unsigned int. *)
Definition actual (a : form) n :=
  match a with
  | UShort | UInt => VaList.Integer u32 n
  | Size | Long => VaList.Integer i64 n
  | ULong => VaList.Integer u64 n
  | LongLong => VaList.LongLong true n
  | ULongLong => VaList.LongLong false n
  | Byte | UByte | Short | Int | Octet | Character => VaList.Integer i32 n
  end.
Definition fmt (a : form * Z) := spelling a.1.
Definition args (_ : unit) (a : form * Z) := [actual a.1 a.2].

Section Scalar.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable im : integral_model W O E.
  Variable cm : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.
  Local Notation action := (scalar im cm).

  Definition no_data (_ : unit) (_ : form * Z) : iProp Σ := emp%I.
  Definition scalar_api k := direct fmt args no_data action runtime owned [k].
  Definition scalar_va := va_api fmt args no_data action runtime owned.

  Lemma wp_forward_scalar k name value client api :
    forwards (params name [value] [k]) api ->
    fntbl_entry client (forwarder (params name [value] [k]) api) -∗
    scalar_api k api -∗ scalar_api k client.
  Proof.
    exact (wp_forward_input fmt args no_data action runtime owned [k] name [value]
      client api eq_refl).
  Qed.

  Definition post f a n w v :=
    (cstring_fraction f.1 f.2 (spelling a) ∗ ∃ out after,
      ⌜action (a,n) w out after ∧
        match out with
        | Returned x => result im cm (interpret a n) after x
        | Raised _ => True
        end⌝ ∗ new_ref_result runtime owned out after v)%I.

  Lemma scalar_post f a n w v :
    cstring_fraction f.1 f.2 (spelling a) -∗
    object_post runtime owned (action (a,n) w) v -∗ post f a n w v.
  Proof.
    iIntros "Hf H". iDestruct "H" as ([x|e] after Hrun) "H".
    - iFrame "Hf". iExists (Returned x),after. iFrame. iPureIntro.
      split; first done. by eapply payload.
    - iFrame "Hf". iExists (Raised e),after. by iFrame.
  Qed.

  Theorem wp_scalar k api f a arg n w :
    classify (actual a n) = k -> denotes arg (actual a n) ->
    scalar_api k api -∗ cstring_fraction f.1 f.2 (spelling a) -∗ runtime w None -∗
    WP Call (Val api) [Val f.1;Val arg] {{ post f a n w }}.
  Proof.
    iIntros (Hkind Harg) "Hapi Hf Hw". subst k.
    have Hargs : Forall2 denotes [arg] (args tt (a,n)) by constructor.
    iPoseProof (wp_build fmt args no_data action runtime owned _ api f [arg] tt (a,n) w
      eq_refl Hargs with "Hapi Hf [] Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "(Hf & _ & H)". by iApply (scalar_post with "Hf H").
  Qed.

  Theorem wp_scalar_va project api f a p n w :
    scalar_va project api -∗ cstring_fraction f.1 f.2 (spelling a) -∗
    VaList.active project p [actual a n] -∗ runtime w None -∗
    WP cursor_call api (f,p) {{ v,
      VaList.active project p [actual a n] ∗ post f a n w v }}.
  Proof.
    iIntros "Hapi Hf Hp Hw".
    iPoseProof (wp_cursor fmt args no_data action runtime owned project api f p tt (a,n) w
      with "Hapi Hf Hp [] Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "(Hf & $ & _ & H)". by iApply (scalar_post with "Hf H").
  Qed.
End Scalar.
