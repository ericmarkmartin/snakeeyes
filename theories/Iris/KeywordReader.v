From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseUnits ParseSparse
  KeywordCode KeywordScan KeywordEvaluate KeywordShape.
From SnakeEyes.Iris Require Import Contract Realization StateStep ParseUnits ParseSparse
  KeywordMachine KeywordRollback KeywordEvaluate KeywordMixed.

(* A parser for a fixed input pair. The reader borrows the format and
   name table, decodes the parameter boundaries, reads the tuple and
   counts the current keyword entries. The machine receives the call
   roots throughout the subsequent callbacks and cleanup. *)
Section Reader.
  Context {Σ : gFunctors} {W O A Y E H F N C D : Type}.
  Variable m : engine W O A Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable held : W -> option E -> O -> iProp Σ.
  Variable slot : A -> D -> cell_state Y -> iProp Σ.
  Variable eligible : O -> Prop.
  Variable permit : A -> O -> W -> Prop.
  Variable reference : H -> option O -> iProp Σ.
  Variable name : F -> text -> iProp Σ.
  Variable table : N -> list text -> iProp Σ.
  Variable cursor : C -> list D -> iProp Σ.

  Variable t : O.
  Variable kw : option O.
  Variable inputs : W -> list O * nat.
  Local Notation args := (ParseSparse.arguments H F N C D).
  Local Notation input := (text * list text * W)%type.
  Local Notation live := (active runtime reference).

  Definition view w obj dict xs count :=
    obj = t /\ dict = kw /\ (xs,count) = inputs w.

  Definition reading (a : args) (s : input) :=
    let '(_,_,f,ns,_,_) := a in
    (name f s.1.1 ∗ table ns s.1.2 ∗ runtime s.2 None)%I.

  Definition decode (s : input) : code O :=
    match read s.1.1 with
    | Some p => compile p s.1.2 (inputs s.2).1 (inputs s.2).2
    | None => Error (Problem WrongCount)
    end.

  Definition reader : binding Σ args (code O) := step reading (λ _ s, decode s) reading.

  Lemma reader_available : realizable reader.
  Proof. apply realize_step. by iIntros (a s) "$". Qed.

  Lemma read_spec n :
    (forall a, one (M.units m) a) ->
    ⊢ reads view (M.units m) (λ _ _,controls m) permit runtime reference name table cursor reader n.
  Proof.
    iIntros (Hone) "!>". iIntros (h k f ns a ds us w p bytes names x d xs count
      (Hfmt & _ & _ & (-> & -> & Hdata) & _)) "(Hh & Hk & Hf & Hns & Ha) Hw".
    have Hp : read bytes = Some p.
    { apply (recover (M.units m) _ us _ names Hfmt).
      apply Forall_forall. intros. apply Hone. }
    iExists ((bytes,names),w). iSplitL "Hf Hns Hw"; first by iFrame.
    iIntros "(Hf & Hns & Hw)". rewrite /header. iFrame. iPureIntro.
    by rewrite /decode /= Hp -Hdata.
  Qed.

  Definition holding h k w err x :=
    (reference h (Some t) ∗ reference k kw ∗ held w err x)%I.

  Definition ops h k :=
    KeywordEvaluate.implementation m (live h k t kw) (holding h k) slot eligible permit.
  Definition entry := implementation reader ops.

  Lemma carry h k :
    updates m runtime held slot eligible permit ->
    updates m (live h k t kw) (holding h k) slot eligible permit.
  Proof.
    intros (Hp & Hg & Hv & Hr & Hs & Hu).
    split; [|split; [|split; [|split; [|split]]]].
    - iIntros (x w He) "(Hh & Hk & Hw)". iMod (Hp x w He with "Hw") as "Hx". by iFrame.
    - iIntros (key w) "(Hh & Hk & Hw)". iMod (Hg key w with "Hw") as "H".
      destruct (fetch m key w) as [[[x|]|e] mid]; by iFrame.
    - iIntros (a x d w Hok) "(Hh & Hk & Hx) Hd".
      iMod (Hv a x d w Hok with "Hx Hd") as "[Hx Hd]". by iFrame.
    - iIntros (x w err) "(Hh & Hk & Hx)".
      iMod (Hr x w err with "Hx") as "Hw". by iFrame.
    - iIntros (why w) "(Hh & Hk & Hw)". iMod (Hs why w with "Hw") as "Hw". by iFrame.
    - iIntros (a y d e w Hreg) "Hd (Hh & Hk & Hw)".
      iMod (Hu a y d e w Hreg with "Hd Hw") as "[Hd Hw]". by iFrame.
  Qed.

  Theorem entry_spec n :
    (forall a, one (M.units m) a) ->
    (forall w, Forall eligible (inputs w).1) ->
    ⊢ mixed_spec view (M.units m) (λ _ _,controls m) permit runtime reference slot
         name table cursor n entry.
  Proof.
    iIntros (Hone Hargs).
    iApply (implement_mixed with "[]"); first by iApply read_spec.
    iIntros "!>" (h k w x d xs count (-> & -> & Hdata)).
    iExists (temporary (holding h k)),eligible.
    iSplit; first by iPureIntro; apply (f_equal fst) in Hdata; rewrite /= in Hdata; rewrite Hdata.
    iApply implementation_spec.
  Qed.

  Theorem entry_available :
    updates m runtime held slot eligible permit -> realizable entry.
  Proof.
    intros Hu. apply realize_implementation; first apply reader_available.
    intros h k. apply engine_available. by apply carry.
  Qed.
End Reader.
