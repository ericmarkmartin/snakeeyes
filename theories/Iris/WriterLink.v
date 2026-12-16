From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Writer.
From SnakeEyes.Iris Require Import Contract Effects Bind ObjectCall Publication BuildCall Writer.
Require SnakeEyes.Iris.BuildInput.

(* A read produces only the operation and its physical inputs. The
   argument loans and effects are used when proving correctness of the
   reader and each step, never when selecting executable instructions. *)
Section Link.
  Context {Σ : gFunctors} {W O R E X A D F B V H : Type}.
  Variable writer : writer W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable private damaged : R -> text -> iProp Σ.
  Variable svc : services Σ R O E.
  Variable fields : X -> list A.
  Variable action : A -> instruction W E.
  Variable loan : A -> iProp Σ.
  Variable erase : A -> D.
  Variable step : D -> R -> program Σ (api_result text E).
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.
  Variable publish : binding Σ (api_result O E) V.

  Definition machine := dispatch (λ ps, Writer.execute svc (step <$> ps)).
  Definition worker :=
    owned_binding (E:=E) denotes owns (publish_binding machine publish).
  Definition projected x := erase <$> fields x.
  Definition resources x := loans loan (fields x).
  Definition formatted x := Writer.format writer (action <$> fields x).
  Definition step_rules :=
    (□ ∀ a, step_spec runtime private damaged (action a) (loan a) (step (erase a)))%I.

  Theorem execute :
    Writer.spec writer runtime hold private damaged svc -∗
    step_rules -∗ publication_spec runtime hold denotes owns publish -∗
    make_spec runtime resources resources formatted projected worker.
  Proof.
    iIntros "Hsvc #Hsteps #Hpub".
    iDestruct "Hsvc" as "(#Hstart & #Hclose & #Habort)".
    iIntros "!>" (x w) "Hinputs Hw".
    iApply (publish_run runtime hold denotes owns machine publish (projected x)
      (formatted x) w (λ _ _, resources x) with "Hpub").
    iPoseProof (prepare writer runtime hold private damaged svc action loan
      (λ a, step (erase a)) (fields x) with "[] Hsteps Hinputs Hw") as "H".
    { by repeat iSplit. }
    rewrite /run_effect /machine /dispatch /projected /= list_fmap_compose.
    iExact "H".
  Qed.

  Variable format : F -> X -> iProp Σ.
  Variable source : B -> X -> iProp Σ.

  Theorem link read :
    read_spec format source projected read -∗
    Writer.spec writer runtime hold private damaged svc -∗
    step_rules -∗ publication_spec runtime hold denotes owns publish -∗
    BuildCall.spec runtime format source resources resources formatted
      (BuildInput.implement read worker).
  Proof.
    iIntros "Hread Hsvc Hstep Hpub".
    iApply (from_read with "Hread"). by iApply (execute with "Hsvc Hstep Hpub").
  Qed.
End Link.
