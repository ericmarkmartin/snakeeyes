From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Text PathConversion PathDispatch.

Definition same_kind (a b : path_kind) :=
  match a,b with
  | TextPath,TextPath | BytesPath,BytesPath => true
  | _,_ => false
  end.

Section Conversion.
  Context {W O E : Type}.
  Variable m : path_model W O E.
  Variable kind : path_kind.

  (* The zero check runs on the output of transcoding. A byte sequence
     can contain zero even when the original text did not, or vice versa
     when a custom codec is in use. *)
  Definition zero_free w x :=
    match view m w x with
    | Some (_,data) => negb (existsb (Z.eqb 0) data)
    | None => false
    end.
  Definition inspect_output := check_value m zero_free (EmbeddedNUL kind).

  Lemma inspect_exact x w data out after :
    view m w x = Some (kind,data) ->
    inspect_output x w out after <-> check m kind x w out after.
  Proof.
    intros Hx. rewrite /inspect_output /check_value /zero_free /check Hx.
    split.
    - intros H. exists data. split; first done.
      by destruct (existsb _ data).
    - intros (bytes & Heq & H). injection Heq as ->.
      by destruct (existsb _ bytes).
  Qed.

  (* This is the codec boundary. Its successful result has the requested
     representation, remains readable during release of the input and
     meets the selected filesystem policy in the original world. *)
  Definition valid_transcode :=
    ∀ path source data w y built ready,
      source <> kind -> view m w path = Some (source,data) ->
      transcode m kind path data w (Returned y) built ->
      release m path None built ready ->
      ∃ output, view m built y = Some (kind,output) /\
        view m ready y = Some (kind,output) /\ compatible m kind w data output.

  Definition exchange path data :=
    chain (cleanup (release m) path (transcode m kind path data)) inspect_output.

  Lemma exchange_exact path source data w out after :
    valid_transcode -> source <> kind -> view m w path = Some (source,data) ->
    exchange path data w out after <-> convert_path m kind path data w out after.
  Proof.
    intros Hcodec Hkind Hpath. split.
    - intros (encoded & ready & (built & Hrun & Hdrop) & Hcheck).
      exists encoded,built,ready. split; first done. split; first done.
      destruct encoded as [y|e]; last done.
      destruct (Hcodec _ _ _ _ _ _ _ Hkind Hpath Hrun Hdrop)
        as (output & Hb & Hr & Hcompatible).
      exists output. split; first done. split; first done. split; first done.
      by apply (inspect_exact _ _ _ _ _ Hr).
    - intros (encoded & built & ready & Hrun & Hdrop & Hcheck).
      exists encoded,ready. split; first by exists built.
      destruct encoded as [y|e]; last done.
      destruct Hcheck as (output & _ & Hr & _ & Hcheck).
      by apply (inspect_exact _ _ _ _ _ Hr).
  Qed.

End Conversion.

Theorem choose_path {W O E} (m : path_model W O E) kind path source data w out after :
  valid_transcode m kind -> view m w path = Some (source,data) ->
  (if same_kind source kind then inspect_output m kind path w
   else exchange m kind path data w) out after <-> make_path m kind path w out after.
Proof.
  intros Hcodec Hv. rewrite /make_path Hv.
  destruct source,kind; try by apply (inspect_exact _ _ _ _ _ _ _ Hv).
  all: eapply exchange_exact; [done| |exact Hv]; discriminate.
Qed.
