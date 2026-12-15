From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Integral Text Codecs BuildScalar.
From SnakeEyes.Iris Require Import Contract Effects Argument Integral Text Codecs BuildInput Bind.

Section Scalar.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable im : integral_model W O E.
  Variable cm : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Local Notation answer := (api_result O E).
  Variable integer character : binding Σ Z answer.
  Variable copy : binding Σ (text * Z) answer.

  (* Constructor inputs are logical values. A concrete implementation
     of copy supplies the singleton bytes and its length together. *)
  Definition constructors : binding Σ request answer :=
    dispatch (λ what, match what with
      | Number n => invoke integer n finish
      | SingleByte b => invoke copy ([b],1%Z) finish
      | Ordinal n => invoke character n finish
      end).

  Definition by_value (s bytes : text) : iProp Σ := ⌜s = bytes⌝%I.
  Definition primitives :=
    (construct_spec im runtime eq MakeInt integer ∗
     ordinal_spec (strings cm) runtime eq character ∗
     sized_input_spec cm runtime by_value eq (CopyBytes Bytes) copy)%I.

  Lemma make_one :
    primitives -∗ make_spec runtime (make im cm) constructors.
  Proof.
    iIntros "(#Hint & #Hchar & #Hcopy) !>". iIntros ([n|b|n] w) "Hw".
    - by iApply ("Hint" $! n n w with "[//] Hw").
    - iPoseProof ("Hcopy" $! [b] 1%Z [b] w with "[//] [//] Hw") as "H".
      iApply (run_effect_wand with "H"). by iIntros (out after _) "_".
    - by iApply ("Hchar" $! n n w with "[//] Hw").
  Qed.

  Definition entry := reindex_binding constructors (λ a : form * Z, interpret a.1 a.2).

  Lemma make_scalar :
    primitives -∗ make_spec runtime (scalar im cm) entry.
  Proof.
    iIntros "H". iPoseProof (make_one with "H") as "#Hmake".
    iIntros "!>" ([a n] w) "Hw". by iApply ("Hmake" $! (interpret a n) w with "Hw").
  Qed.

  Context {F V : Type}.
  Variable format : F -> form * Z -> iProp Σ.
  Variable source : V -> form * Z -> iProp Σ.

  Theorem implement_scalar read :
    BuildInput.read_spec format source read -∗ primitives -∗
    spec runtime format source (scalar im cm) (implement read entry).
  Proof.
    iIntros "Hread Hmake".
    iApply (from_read with "Hread"). by iApply make_scalar.
  Qed.

  Theorem scalar_result api f v a n w :
    spec runtime format source (scalar im cm) api -∗
    format f (a,n) -∗ source v (a,n) -∗ runtime w None -∗
    run_effect runtime api (f,v) (scalar im cm (a,n)) w (λ out after,
      format f (a,n) ∗ source v (a,n) ∗
      ⌜match out with
       | Returned x => result im cm (interpret a n) after x
       | Raised _ => True
       end⌝).
  Proof.
    apply (observe runtime format source (scalar im cm) api f v (a,n) w
      (λ x after, result im cm (interpret a n) after x)). intros. by eapply payload.
  Qed.
End Scalar.
