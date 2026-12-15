From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs Methods
  MethodArithmetic Representation MethodRender.
From SnakeEyes.Iris Require Import Contract Argument Effects Methods MethodComparison
  MethodInvocation RootedOperation Publication OperatorPhase ObjectCall Loan MethodRender.
Require SnakeEyes.Iris.Representation.

Section Rendering.
  Context {Σ : gFunctors} {W Slot E : Type} `{Countable Id}.
  Variable profile : render_profile W Id Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable captured : method_target Id -> iProp Σ.
  Local Notation model := (method_render profile).
  Local Notation methods := (bound_methods profile).
  Local Notation result := (api_result Id E).
  Local Notation value := (binding Σ Id result).
  Local Notation refs := (success_refs hold).

  Local Notation maybe := (api_result (option Id) E).
  Local Notation optional := (binding Σ Id maybe).

  Definition probe_binding (read : binding Σ Id (option Id))
      (prepare : Id -> binding Σ Id (api_result (method_target Id) E))
      (call : binding Σ (method_target Id) result) (drop : binding Σ (method_target Id) unit) : optional.
  Proof.
    refine {| run := λ x Φ, run read x (λ d, match d with
    | Some obj => run (chain_binding (method_binding (prepare obj) call drop)
        (pure_binding Some)) x Φ
    | None => Φ (Returned None)
    end) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand read with "H").
    iIntros ([obj|]) "H"; [by iApply (run_wand with "H Hk")|by iApply "Hk"].
  Defined.

  Lemma implement_probe read prepare call drop :
    special_read_spec methods runtime hold bytes_name read -∗
    (□ ∀ d, prepare_spec methods runtime (logical_receiver hold) captured bytes_name d (prepare d)) -∗
    target_call_spec methods runtime hold captured [] call -∗
    target_drop_spec methods runtime captured drop -∗
    loan_operation runtime hold (accepted_ref hold) (bytes_probe profile)
      (probe_binding read prepare call drop).
  Proof.
    iIntros "#Hread #Hprep #Hcall #Hdrop !>" (x w) "Hx Hw".
    iApply (run_wand read with "(Hread Hx Hw)"). iIntros (d) "(%Hread & Hx & Hw)".
    rewrite /run_effect /bytes_probe. change (method_attrs methods) with
      (method_attrs (MethodRender.methods profile)) in Hread.
    rewrite -Hread. destruct d as [obj|]; last by iExists w; iFrame.
    iPoseProof (run_selected_method methods runtime (logical_receiver hold) hold captured
      bytes_name obj [] (prepare obj) call drop x x w (eq_sym Hread)
      with "(Hprep) Hcall Hdrop [Hx] [] Hw") as "H"; [by iFrame|done|].
    iApply (run_chain runtime _ (pure_binding Some) x (selected_call methods [] obj x)
      (λ y, succeed (Some y)) w _
      (λ out _, hold x ∗ success_refs (accepted_ref hold) out)%I with "H [] []").
    - iIntros (e after _) "[[_ Hx] _]". by iFrame.
    - iIntros (y mid _) "([_ Hx] & _ & Hy) Hw". iExists mid. by iFrame.
  Qed.

  Definition exact_spec (inspect : binding Σ Id bool) : iProp Σ :=
    (□ ∀ x w, hold x -∗ runtime w None -∗ run inspect x (λ exact,
      ⌜exact = exact_bytes model w x⌝ ∗ hold x ∗ runtime w None))%I.

  Definition bytes_binding (inspect : binding Σ Id bool) (retain : value)
      (probe : optional) (validate fallback : value) : value.
  Proof.
    refine {| run := λ x Φ, run inspect x (λ exact, if exact then run retain x Φ
      else run probe x (λ out, match out with
        | Raised e => Φ (Raised e)
        | Returned None => run fallback x Φ
        | Returned (Some obj) => run validate obj Φ
        end)) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand inspect with "H"). iIntros ([]) "H".
    - by iApply (run_wand with "H Hk").
    - iApply (run_wand probe with "H"). iIntros ([[obj|]|e]) "H";
        [by iApply (run_wand with "H Hk")|by iApply (run_wand with "H Hk")|by iApply "Hk"].
  Defined.

  (* Only an absent method chooses the buffer conversion. Propagate
     errors from binding, invoking, and checking the method directly. *)
  Lemma implement_bytes_body inspect retain probe check fallback :
    exact_spec inspect -∗ rooted_operation runtime hold (λ x, succeed x) retain -∗
    loan_operation runtime hold (accepted_ref hold) (bytes_probe profile) probe -∗
    validation_spec profile runtime hold BytesMethod check -∗
    rooted_operation runtime hold (buffer_from model Bytes) fallback -∗
    rooted_operation runtime hold (bytes_body model)
      (bytes_binding inspect retain probe check fallback).
  Proof.
    iIntros "#Hi #Hretain #Hprobe #Hcheck #Hfallback !>" (x w) "Hx Hw".
    iApply (run_wand inspect with "(Hi Hx Hw)"). iIntros (exact) "(-> & Hx & Hw)".
    rewrite /run_effect /bytes_body. destruct (exact_bytes model w x).
    - by iApply ("Hretain" with "Hx Hw").
    - iApply (run_wand probe with "(Hprobe Hx Hw)"). iIntros (out) "H".
      iDestruct "H" as (mid Hprobe) "([Hx Ho] & Hw)". destruct out as [[obj|]|e].
      + iApply (run_wand check with "(Hcheck Ho Hw)"). iIntros (out) "H".
        iDestruct "H" as (after Hvalidated) "[Ho Hw]". iExists after. iFrame.
        iPureIntro. by exists (Returned (Some obj)), mid.
      + iApply (run_wand fallback with "(Hfallback Hx Hw)"). iIntros (out) "H".
        iDestruct "H" as (after Hbuffer) "[Hrefs Hw]". iExists after. iFrame.
        iPureIntro. by exists (Returned None), mid.
      + iExists mid. iFrame. iPureIntro. by exists (Raised e), mid.
  Qed.

  Definition null_spec (missing : binding Σ unit result) : iProp Σ :=
    (□ ∀ w, runtime w None -∗ run_effect runtime missing tt
      (input_call (codecs model) (CopyBytes Bytes) null_text) w (λ out _, refs out))%I.

  Lemma implement_bytes body missing :
    rooted_operation runtime hold (bytes_body model) body -∗ null_spec missing -∗
    loan_operation runtime (accepted_ref hold) hold (render model AsBytes)
      (optional_binding body missing).
  Proof.
    iIntros "#Hbody #Hmissing !>" ([x|] w) "Ha Hw".
    - by iApply ("Hbody" with "Ha Hw").
    - by iApply (run_effect_frame with "Ha (Hmissing Hw)").
  Qed.

  Lemma publish_bytes {P V Handle} (argument : P -> option Id -> iProp Σ)
      resolve denotes (owns : Handle -> Id -> iProp Σ) (publish : binding Σ result V) entry :
    loan_spec runtime argument (accepted_ref hold) resolve -∗
    publication_spec runtime hold denotes owns publish -∗
    loan_operation runtime (accepted_ref hold) hold (render model AsBytes) entry -∗
    Iris.Representation.render_spec model runtime argument AsBytes
      (owned_binding denotes owns (loan_binding resolve (publish_binding entry publish))).
  Proof. exact (publish_loan runtime argument (accepted_ref hold) hold resolve denotes owns
    publish (render model AsBytes) entry). Qed.
End Rendering.
