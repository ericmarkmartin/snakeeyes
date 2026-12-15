From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs Representation.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall Keyed Temporary.
Require SnakeEyes.Iris.Codecs.

Section Rendering.
  Context {Σ : gFunctors} {W O E H I V : Type}.
  Variable model : render_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable argument : H -> option O -> iProp Σ.
  Variable flag : I -> Z -> Prop.
  Let cm := codecs model.
  Let tm := strings cm.

  Definition render_spec op := unary_spec runtime argument (render model op).
  Definition format_spec :=
    keyed_spec runtime receiver argument (λ _ _ _, True%type) (format_call model).
  Definition buffer_from_spec kind := unary_spec runtime receiver (buffer_from model kind).
  Definition bytes_repr_spec (entry : binding Σ (H * I) (api_result O E)) : iProp Σ :=
    (□ ∀ p i x smart data w, ⌜flag i smart⌝ -∗ ⌜buffer cm Bytes w x = Some data⌝ -∗
      receiver p x -∗ runtime w None -∗
      run_effect runtime entry (p,i) (build tm (bytes_literal smart data)) w
        (λ _ _, receiver p x))%I.

  Lemma run_ascii api p arg w :
    render_spec Ascii api -∗ argument p arg -∗ runtime w None -∗
    run api p (λ out, ∃ after, argument p arg ∗ runtime after (pending_error out) ∗
      ⌜match out with
        | Returned y => ∃ s, string_view tm after y s ∧ Forall ascii_range s
        | Raised _ => True end⌝)%I.
  Proof.
    iIntros "Hapi Hp Hw". iApply (run_unary with "Hapi Hp Hw").
    iIntros (out after Hstep) "Hp Hw". iExists after. iFrame. iPureIntro.
    destruct out; [eapply ascii_success; eassumption|done].
  Qed.

  Lemma run_exact_string_format api p empty x w :
    exact_string tm w x = true ->
    format_spec api -∗ receiver p x -∗ argument empty None -∗ runtime w None -∗
    run api (p,empty) (λ out, ⌜out = Returned x⌝ ∗ receiver p x ∗
      argument empty None ∗ runtime w None)%I.
  Proof.
    iIntros (Hx) "Hapi Hp Hempty Hw".
    iApply (run_keyed with "Hapi Hp Hempty Hw"); first done.
    iIntros (out after Hstep) "Hp Hempty Hw".
    rewrite /format_call /format_body Hx in Hstep. destruct Hstep as [-> ->]. by iFrame.
  Qed.

  Lemma run_bytes_from_integer api p x w :
    exact_integer model w x = true ->
    buffer_from_spec Bytes api -∗ receiver p x -∗ runtime w None -∗
    run api p (λ out, ∃ e after, ⌜out = Raised e⌝ ∗ receiver p x ∗ runtime after (Some e))%I.
  Proof.
    iIntros (Hx) "Hapi Hp Hw". iApply (run_unary with "Hapi Hp Hw").
    iIntros (out after Hstep) "Hp Hw".
    destruct (bytes_from_integer model x w out after Hx Hstep) as [e ->].
    iExists e, after. by iFrame.
  Qed.

  Variable owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.

  Definition ascii_bytes_post p arg w r :=
    (argument p arg ∗ owned_post runtime denotes owns (ascii_bytes model release arg w) r)%I.

  (* The arbitrary object may supply its own __repr__. The first call
     establishes the encoder's string precondition at the new world. *)
  Lemma run_ascii_bytes make encoder drop p arg w :
    render_spec Ascii (owned_binding denotes owns make) -∗
    Iris.Codecs.encoder_spec cm runtime receiver ASCII (owned_binding denotes owns encoder) -∗
    release_spec runtime denotes owns release drop -∗ object_loan receiver owns test -∗
    argument p arg -∗ runtime w None -∗
    run make p (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ ascii_bytes_post p arg w z) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗ run encoder h (λ r,
        ⌜∃ value, denotes r value⌝ ∗ run drop v (λ _, ascii_bytes_post p arg w r))))%I.
  Proof.
    iIntros "#Hmake #Hencode Hdrop Hloan Hp Hw".
    iPoseProof ("Hmake" with "Hp Hw") as "H".
    iApply (run_temporary runtime receiver owns denotes test release make encoder drop
      id p w (argument p arg) (render model Ascii arg) (encode_ascii model)
      (ascii_bytes_post p arg w) with "H Hdrop Hloan [] []").
    - iIntros (h obj mid Hrender) "Hobj Hp Hw".
      destruct (ascii_success model arg w obj mid Hrender) as (s & Hview & _).
      iPoseProof ("Hencode" $! h obj s mid with "[Hobj] Hw") as "H"; first by iFrame.
      iApply (run_wand (owned_binding denotes owns encoder) with "H").
      iIntros (out) "H". iDestruct "H" as (after Henc) "[Hobj Hw]".
      iExists after. iFrame. iPureIntro. by exists s.
    - iIntros (r) "Hp Hout". rewrite /ascii_bytes_post /ascii_bytes. by iFrame.
  Qed.
End Rendering.
