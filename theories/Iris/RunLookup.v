From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Lookup FilteredLookup.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall StatusOutput Lookup.

(* Eliminate the lookup contracts at a known outcome while retaining the
   actual handle and status returned by the binding. *)
Section At.
  Context {Σ : gFunctors} {W O E H P V : Type}.
  Variable model : lookup_model W O E.
  Variable kind : lookup_kind.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : H -> O -> iProp Σ.
  Variable unicode : W -> O -> Prop.
  Variable denotes : V -> option P -> Prop.
  Variable owns : P -> O -> iProp Σ.
  Local Notation args := (H * H)%type.
  Local Notation item out := ((encode_result id None out).1).
  Variable x k : O.
  Variable p q : H.
  Variable w : W.
  Local Notation valid := (valid_key unicode kind w k).

  Lemma run_get_at (read : binding Σ args V) out after :
    valid -> effect_at (get model kind x k) w out after ->
    get_spec model runtime receive unicode kind (owned_binding denotes owns read) -∗
    receive p x -∗ receive q k -∗ runtime w None -∗
    run read (p,q) (λ v, receive p x ∗ receive q k ∗ result_reference denotes owns out v ∗
      runtime after (pending out))%I.
  Proof.
    iIntros (Hvalid Hat) "#Hapi Hp Hq Hw".
    iApply (run_wand read with "(Hapi [//] Hp Hq Hw)").
    iIntros (v) "H". iDestruct "H" as (actual) "[Hv H]".
    iDestruct "H" as (last Hstep) "[[Hp Hq] Hw]".
    destruct (proj1 (Hat actual last) Hstep) as [-> ->]. by iFrame.
  Qed.

  Lemma run_optional_at (read : binding Σ args (Z * V)) out after :
    valid -> effect_at (optional_lookup model kind x k) w out after ->
    optional_spec model runtime receive unicode kind
      (status_output denotes owns optional_status (λ r, item r) read) -∗
    receive p x -∗ receive q k -∗ runtime w None -∗
    run read (p,q) (λ pair, receive p x ∗ receive q k ∗
      ⌜pair.1 = optional_status out⌝ ∗ optional_owned denotes owns (item out) pair.2 ∗
      runtime after (pending out))%I.
  Proof.
    iIntros (Hvalid Hat) "#Hapi Hp Hq Hw".
    iApply (run_wand read with "(Hapi [//] Hp Hq Hw)").
    iIntros (pair) "H". iDestruct "H" as (actual Hstatus) "[Hv H]".
    iDestruct "H" as (last Hstep) "[[Hp Hq] Hw]".
    destruct (proj1 (Hat actual last) Hstep) as [-> ->]. by iFrame.
  Qed.

  Lemma run_presence_at policy read raw mid out after :
    valid -> effect_at (optional_lookup model kind x k) w raw mid ->
    effect_at (finish_presence model policy raw) mid out after ->
    presence_spec model runtime receive unicode kind policy read -∗
    receive p x -∗ receive q k -∗ runtime w None -∗
    run read (p,q) (λ r, receive p x ∗ receive q k ∗ ⌜r = out⌝ ∗
      runtime after (pending out))%I.
  Proof.
    iIntros (Hvalid Hraw Hfinish) "#Hapi Hp Hq Hw".
    iApply (run_wand read with "(Hapi [//] Hp Hq Hw)").
    iIntros (actual) "H". iDestruct "H" as (last Hstep) "[[Hp Hq] Hw]".
    apply (check_optional_at model _ policy _ _ _ _ _ Hraw) in Hstep.
    destruct (proj1 (Hfinish actual last) Hstep) as [-> ->]. by iFrame.
  Qed.
End At.
