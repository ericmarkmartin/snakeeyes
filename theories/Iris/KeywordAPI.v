From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text ParseArgs ParseKeywords KeywordCode KeywordFlow.
From SnakeEyes.Iris Require Import Contract Realization ArgumentSlots KeywordCode KeywordFlow.

(* One entry point, with a well-typed object-only format and a valid
   tuple and optional dictionary. The view fixes only the positional
   values and dictionary size at entry. Lookups use the current world. *)
Definition valid {W O : Type} (view : W -> O -> option O -> list O -> nat -> Prop)
    n w p bytes names t kw xs count :=
  matches p bytes /\ signature p names /\ arity p <= 8 /\ arity p = n /\
  view w t kw xs count.

Definition parameters (H F N A P : Type) := (H * H * F * N * A * list P)%type.

Section API.
  Context {Σ : gFunctors} {W O E H F N A P V : Type}.
  Variable view : W -> O -> option O -> list O -> nat -> Prop.
  Variable m : O -> option O -> operations W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable cell : P -> V -> iProp Σ.
  Variable encode : W * O -> V.
  Variable reference : H -> option O -> iProp Σ.
  Variable name : F -> text -> iProp Σ.
  Variable table : N -> list text -> iProp Σ.
  Variable cursor : A -> list P -> iProp Σ.
  Local Notation input := (parameters H F N A P).
  Local Notation result := (api_result unit E).
  Local Notation entry := (binding Σ input result).

  Definition header h k f ns a ps t kw bytes names :=
    (reference h (Some t) ∗ reference k kw ∗ name f bytes ∗ table ns names ∗ cursor a ps)%I.

  Definition dynamic_spec n (api : entry) :=
    (□ ∀ h k f ns a ps old p bytes names t kw w xs count,
      ⌜valid view n w p bytes names t kw xs count ∧ length ps = n⌝ -∗
      header h k f ns a ps t kw bytes names -∗ cells cell ps old -∗ runtime w None -∗
      run api (h,k,f,ns,a,ps) (λ answer, header h k f ns a ps t kw bytes names ∗
        post runtime cell encode (K.run (m t kw) (compile p names xs count)) w ps old answer))%I.

  Variable read : binding Σ input (code O).
  Variable ops : H -> H -> services Σ O E P.

  Definition implementation : entry.
  Proof.
    refine {| run := λ arg Φ, let '(h,k,_,_,_,ps) := arg in
      run read arg (λ task, run (interpret (ops h k) task) ps Φ) |}.
    iIntros ([[[[[h k] f] ns] a] ps] Φ Ψ) "H Hk".
    iApply (run_wand with "H"). iIntros (task) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Definition reads n :=
    (□ ∀ h k f ns a ps p bytes names t kw w xs count,
      ⌜valid view n w p bytes names t kw xs count ∧ length ps = n⌝ -∗
      header h k f ns a ps t kw bytes names -∗ runtime w None -∗
      run read (h,k,f,ns,a,ps) (λ task,
        ⌜task = compile p names xs count⌝ ∗ header h k f ns a ps t kw bytes names ∗
        runtime w None))%I.

  Variable held : W -> O -> iProp Σ.
  Variable eligible : O -> Prop.
  Definition implements :=
    (□ ∀ h k w t kw xs count, ⌜view w t kw xs count⌝ -∗
      ⌜Forall eligible xs⌝ ∗ supports (m t kw) runtime cell encode held eligible (ops h k))%I.

  Theorem implement_dynamic n :
    reads n -∗ implements -∗ dynamic_spec n implementation.
  Proof.
    iIntros "#Hread #Himpl !>" (h k f ns a ps old p bytes names t kw w xs count Hvalid)
      "Hargs Hp Hw".
    iPoseProof ("Hread" $! h k f ns a ps p bytes names t kw w xs count
      with "[] Hargs Hw") as "H"; first done.
    destruct Hvalid as [(_ & [Hnames _] & _ & Harity & Hview) Hlen].
    iDestruct ("Himpl" $! h k w t kw xs count with "[]") as "[%Hall #Hsvc]"; first done.
    iApply (run_wand with "H"). iIntros (task) "(-> & Hargs & Hw)".
    iPoseProof (run_compiled _ _ _ _ _ _ _ p names xs count w ps old Hall
      with "Hsvc Hw Hp") as "H"; first by rewrite Hnames Harity Hlen.
    iApply (run_wand with "H"). by iIntros (answer) "$".
  Qed.

  Lemma realize_implementation :
    realizable read -> (forall h k, available (ops h k)) -> realizable implementation.
  Proof.
    iIntros (Hread Hops [[[[[h k] f] ns] a] ps] Φ) "H".
    iMod (Hread _ _ with "H") as (task) "H".
    by iApply (realize_interpret _ task (Hops h k)).
  Qed.
End API.

(* va_copy provides a private traversal. The output destinations are
   decoded from that snapshot rather than supplied by the proof. *)
Section Cursor.
  Context {Σ : gFunctors} {W O E H F N A P V : Type}.
  Variable snapshot : binding Σ A (list P).
  Variable direct : binding Σ (parameters H F N unit P) (api_result unit E).

  Definition copied : binding Σ (parameters H F N A P) (api_result unit E).
  Proof.
    refine {| run := λ arg Φ,
      run snapshot arg.1.2 (λ ps, run direct (arg.1.1,tt,ps) Φ) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (ps) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Lemma realize_copied : realizable snapshot -> realizable direct -> realizable copied.
  Proof.
    iIntros (Hread Hentry a Φ) "H". iMod (Hread a.1.2 _ with "H") as (ps) "H".
    by iApply Hentry.
  Qed.

  Variable view : W -> O -> option O -> list O -> nat -> Prop.
  Variable m : O -> option O -> operations W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable cell : P -> V -> iProp Σ.
  Variable encode : W * O -> V.
  Variable reference : H -> option O -> iProp Σ.
  Variable name : F -> text -> iProp Σ.
  Variable table : N -> list text -> iProp Σ.
  Variable cursor : A -> list P -> iProp Σ.

  Lemma implement_cursor n :
    (□ ∀ a ps, cursor a ps -∗ run snapshot a (λ actual, ⌜actual = ps⌝ ∗ cursor a ps)) -∗
    dynamic_spec view m runtime cell encode reference name table (λ _ _,emp) n direct -∗
    dynamic_spec view m runtime cell encode reference name table cursor n copied.
  Proof.
    iIntros "#Hread #Hparse !>" (h k f ns a ps old p bytes names t kw w xs count Hvalid)
      "(Ht & Hk & Hf & Hnames & Ha) Hp Hw".
    iApply (run_wand with "(Hread Ha)"). iIntros (actual) "[-> Ha]".
    iPoseProof ("Hparse" $! h k f ns tt ps old p bytes names t kw w xs count
      with "[//] [Ht Hk Hf Hnames] Hp Hw") as "H"; first by iFrame.
    iApply (run_wand with "H"). iIntros (answer) "[($ & $ & $ & $ & _) $]". done.
  Qed.
End Cursor.
