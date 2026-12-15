From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Floating.
From SnakeEyes.Iris Require Import Contract Effects.

Section Floating.
  Context {Σ : gFunctors} {W O E D H V : Type}.
  Variable m : floating_model W O E D.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable represents : V -> D -> Prop.

  (* The logical extraction result carries no ABI sentinel. A binding
     can distinguish the two possible meanings of the same encoding
     using the exception indicator. *)
  Definition extract_spec op (entry : binding Σ H (api_result D E)) :=
    unary_spec runtime receiver (extract m op) entry.

  Lemma run_payload entry h x d w :
    float_payload m w x = Some d ->
    extract_spec FloatValue entry -∗ receiver h x -∗ runtime w None -∗
    run entry h (λ out, ⌜out = Returned d⌝ ∗ receiver h x ∗ runtime w None)%I.
  Proof.
    iIntros (Hx) "Hapi Hh Hw".
    iApply (run_unary_known runtime receiver (extract m FloatValue) entry h x w (Returned d) w
      with "Hapi Hh Hw"). unfold extract, as_double. by rewrite Hx.
  Qed.

  Lemma run_component (imag : bool) entry h x parts w :
    complex_payload m w x = Some parts ->
    extract_spec (if imag then ImagPart else RealPart) entry -∗
    receiver h x -∗ runtime w None -∗
    run entry h (λ out, ⌜out = Returned (component imag parts)⌝ ∗
      receiver h x ∗ runtime w None)%I.
  Proof.
    iIntros (Hx) "Hapi Hh Hw".
    iApply (run_unary_known runtime receiver
      (extract m (if imag then ImagPart else RealPart)) entry h x w
      (Returned (component imag parts)) w with "Hapi Hh Hw").
    destruct imag; unfold extract; by rewrite Hx.
  Qed.

  Definition limit_spec which (entry : binding Σ unit V) : iProp Σ :=
    (□ ∀ w err, runtime w err -∗ run entry tt (λ v,
       ⌜represents v (bound m which)⌝ ∗ runtime w err))%I.

  Definition from_double_spec ctor (entry : binding Σ V (api_result O E)) : iProp Σ :=
    (□ ∀ v d w, ⌜represents v d⌝ -∗ runtime w None -∗
      run_effect runtime entry v (build m (ctor d)) w (λ _ _, emp))%I.

  Definition complex_spec (entry : binding Σ (V * V) (api_result O E)) : iProp Σ :=
    (□ ∀ v u r i w, ⌜represents v r⌝ -∗ ⌜represents u i⌝ -∗ runtime w None -∗
      run_effect runtime entry (v,u) (build m (BoxComplex r i)) w (λ _ _, emp))%I.

  Definition parse_spec (entry : binding Σ H (api_result O E)) :=
    unary_spec runtime receiver (parse_call m) entry.

  Definition info_spec (entry : binding Σ unit (api_result O E)) : iProp Σ :=
    (□ ∀ w, runtime w None -∗
      run_effect runtime entry tt (info_call m) w (λ _ _, emp))%I.

  (* Feed a returned value straight into an allocating constructor.
     Neither the caller nor the constructor needs any arithmetic. *)
  Lemma run_limit which ctor get make w :
    limit_spec which get -∗ from_double_spec ctor make -∗ runtime w None -∗
    run get tt (λ v, run_effect runtime make v (build m (ctor (bound m which))) w (λ _ _, emp)%I).
  Proof.
    iIntros "#Hget #Hmake Hw". iApply (run_wand with "(Hget Hw)").
    iIntros (v) "[%Hv Hw]". by iApply ("Hmake" with "[//] Hw").
  Qed.

  Lemma run_limits lo hi make w :
    limit_spec MinNormal lo -∗ limit_spec MaxFinite hi -∗ complex_spec make -∗
    runtime w None -∗ run lo tt (λ v, run hi tt (λ u,
      run_effect runtime make (v,u)
        (build m (BoxComplex (bound m MinNormal) (bound m MaxFinite))) w (λ _ _, emp)%I)).
  Proof.
    iIntros "#Hlo #Hhi #Hmake Hw". iApply (run_wand with "(Hlo Hw)").
    iIntros (v) "[%Hv Hw]". iApply (run_wand with "(Hhi Hw)").
    iIntros (u) "[%Hu Hw]". by iApply ("Hmake" $! v u (bound m MinNormal) (bound m MaxFinite) w with "[//] [//] Hw").
  Qed.
End Floating.
