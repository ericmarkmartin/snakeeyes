From Stdlib Require Import Bool ZArith Lia.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed SequenceStorage Result Length.
From SnakeEyes.Iris Require Import Contract Ownership Reference Publication Size SequenceStorage.
From SnakeEyes.Palladium Require Import Language Execution Binding Resources Typing Sequences
  Length Scalars Scope Refinement Analysis Infer AbstractCalls Unreachable.

Lemma register_value rs zs i test :
  registers rs zs -> rs !! i = Some test ->
  ∃ z, zs !! i = Some z ∧ contains test z.
Proof.
  intros Hall. induction Hall in i |- *; destruct i; simpl; try discriminate.
  - intros [= <-]. by eexists.
  - by apply IHHall.
Qed.

Section Typing.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
    !ghost_varG Σ (machine_state (sequence_state Id) Id)}.
  Variable mode : precision.
  Variable limit : Z.
  Variable fault : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable family : array_kind.
  Local Notation model := (sequence_model limit fault).
  Local Notation aux := (sequence_extra fault γ η).
  Local Notation core := (graph_runtime objects γ id aux).
  Local Notation context d xs info := (alias_context γ η x header d family xs info).
  Local Notation post r := (observed (Σ := Σ) (W := sequence_state Id) (admits fault r)).
  Local Notation check := (typed_regs model γ δ objects aux).
  Implicit Types (Γ : environment Σ (sequence_state Id) Id) (zs : list Z)
    (info : facts) (r : report) (w : sequence_state Id) (d : nat) (items : list Id).

  Lemma weaken_report Γ zs body a b :
    included a b -> check Γ zs body (post a) -> check Γ zs body (post b).
  Proof.
    intros Hle Hbody. eapply typed_post; first exact Hbody.
    iIntros (w out) "%Hout". iPureIntro. by eapply included_result.
  Qed.

  Lemma infer_branch Γ zs i z range yes no a b r :
    zs !! i = Some z -> contains range z ->
    (∀ ra, a = Some ra -> check Γ zs yes (post ra)) ->
    (∀ rb, b = Some rb -> check Γ zs no (post rb)) ->
    choose range a b = Some r -> check Γ zs (IfZero i yes no) (post r).
  Proof.
    intros Hi Hrange Hyes Hno. have Htest := classify_sound _ _ Hrange.
    rewrite /choose. destruct (classify range).
    - intros Ha. eapply TyIfZero; [exact Hi| |congruence]. intros _. by apply Hyes.
    - intros Hb. eapply TyIfZero; [exact Hi|congruence|]. intros _. by apply Hno.
    - destruct a as [ra|], b as [rb|]; try discriminate. intros [= <-].
      destruct (covered_by_join ra rb) as [Hleft Hright].
      eapply TyIfZero; first exact Hi.
      + intros _. by apply (weaken_report _ _ _ _ _ Hleft), Hyes.
      + intros _. by apply (weaken_report _ _ _ _ _ Hright), Hno.
  Qed.

  Lemma infer_read d items info w :
    predicts_count items (stored_count info) ->
    core w None -∗ evidence (context d items info) w -∗
    ⌜admits fault (measure limit info) (length_result (inspect_length limit fault w x))⌝.
  Proof.
    iIntros (Hcount) "Hw Henv". iEval (rewrite alias_permission) in "Henv".
    iDestruct "Henv" as "[Hpub %Hslot]".
    iDestruct (observe_sequence with "Hw Hpub") as %[Hvalid Hrow].
    iPureIntro. exact (measurement_sound limit fault w x header family items info
      Hvalid Hrow Hcount Hslot).
  Qed.

  Lemma infer_bind d items info zs i next r :
    (i < S d)%nat -> predicts_count items (stored_count info) ->
    (∀ range, success (measure limit info) = Some range ->
      ∀ z, contains range z -> check (context d items info) (z::zs) next (post r)) ->
    (exceptional (measure limit info) = true -> exceptional r = true) ->
    check (context d items info) zs (BindLength i next) (post r).
  Proof.
    intros Hi Hcount Hnext Herror.
    eapply bind_refinement with (x := x) (P := covers (measure limit info))
      (R := λ e, exceptional (measure limit info) = true ∧ e = fault).
    - by apply alias_index.
    - iIntros (w) "Hw Henv".
      iDestruct (infer_read d items info w Hcount with "Hw Henv") as %Hmeasured.
      iPureIntro. by destruct (length_result (inspect_length limit fault w x)).
    - iIntros (e w [He ->]) "_". iPureIntro. split; [by apply Herror|done].
    - intros z. rewrite /covers. destruct (success _) as [range|] eqn:Hrange; last done.
      by apply (Hnext range).
  Qed.

  Lemma infer_abort d items info zs rs i next :
    (i < S d)%nat -> registers rs zs -> check_scope (S d) (length rs) next = true ->
    check (context d items info) zs (Call AbortCall i next) (post only_error).
  Proof.
    intros Hi Hregs Hscope. have Hx : names (context d items info) !! i = Some x by apply alias_index.
    eapply TyCall with (x := x) (Δ := unreachable (context d items info));
      [done|apply same_unreachable_names| |].
    - apply typed_by_update. iIntros (w) "Hx Hw _". iSplit.
      { iPureIntro. by exists (Raised fault), w. }
      iIntros (out after [-> ->]). iMod (raise_fault with "Hw") as "Hw". by iFrame.
    - eapply type_unreachable with (i := i) (x := x); [done|exact Hx|].
      have Hlen : length (names (context d items info)) = S d.
      { clear Hi Hx Hscope. induction d; first done. simpl. by rewrite IHd. }
      have Heq : length rs = length zs by apply (Forall2_length contains).
      by rewrite Hlen -Heq.
  Qed.

  (* Successful analysis synthesizes a derivation in the original
     typing judgment. The concrete identities of the elements are
     universally quantified and do not appear in the analyzer. *)
  Theorem infer_sound body d items info rs zs r :
    check_scope (S d) (length rs) body = true ->
    predicts_count items (stored_count info) ->
    registers rs zs ->
    infer mode limit family info rs body = Some r ->
    check (context d items info) zs body (post r).
  Proof.
    induction body as [i next IH|f i next IH|i|z|i next IH|i yes IHyes no IHno|
      i|i n next IH|f i yes IHyes no IHno|i] in d, items, info, rs, zs, r |- *;
      intros Hscope Hcount Hregs Hresult; simpl in Hscope, Hresult;
      rewrite ?andb_true_iff ?Nat.ltb_lt in Hscope; try discriminate.
    - destruct Hscope as [Hi Hnext]. eapply TyCopy with (x := x); first by apply alias_index.
      exact (IH (S d) items info rs zs r Hnext Hcount Hregs Hresult).
    - destruct Hscope as [Hi Hnext]. destruct (always_aborts f) eqn:Hstop.
      { destruct f; try discriminate. injection Hresult as <-. by eapply infer_abort. }
      destruct (allowed family f) eqn:Hallow; last discriminate.
      destruct (infer _ _ _ _ _ _) as [a|] eqn:Hnext' in Hresult; last discriminate.
      injection Hresult as <-.
      eapply TyCall with (x := x) (Δ := context d (next_items f x items) (update_facts mode f info)).
      + by apply alias_index.
      + apply alias_identities.
      + exact (call_abstract limit fault γ η δ x header mode f d family items info a Hallow).
      + eapply weaken_report; first apply added_error.
        eapply IH; [exact Hnext|by apply update_count|exact Hregs|exact Hnext'].
    - injection Hresult as <-. eapply TyLength with (x := x); first by apply alias_index.
      eapply typed_by_contract with
        (P := λ w, admits fault (measure limit info) (length_result (inspect_length limit fault w x))).
      + apply length_contract.
      + intros w. by apply infer_read.
      + iIntros (w out after Hmeasured Hstep) "_". apply size_exact in Hstep as [-> _]. done.
    - injection Hresult as <-. apply TyConstant. iIntros (w) "_". iPureIntro. split; apply Z.le_refl.
    - destruct Hscope as [Hi Hnext]. destruct (success _) as [range|] eqn:Hrange in Hresult.
      + destruct (infer _ _ _ _ _ _) as [a|] eqn:Hnext' in Hresult; last discriminate.
        injection Hresult as <-. eapply infer_bind; [done|done| |].
        * intros value Hvalue z Hz. rewrite Hrange in Hvalue. injection Hvalue as <-.
          eapply weaken_report; first apply added_error.
          apply (IH d items info (range::rs) (z::zs) a); [done|done|by constructor|exact Hnext'].
        * simpl. by intros ->.
      + injection Hresult as <-. eapply infer_bind; [done|done| |done].
        intros value Hvalue. congruence.
    - destruct Hscope as [[_ Hy] Hn]. destruct (rs !! i) as [test|] eqn:Htest; last discriminate.
      destruct (register_value _ _ _ _ Hregs Htest) as (z & Hz & Hrange).
      eapply infer_branch; [exact Hz|exact Hrange| | |exact Hresult].
      + intros ra Ha. by apply (IHyes d items info rs zs ra).
      + intros rb Hb. by apply (IHno d items info rs zs rb).
    - destruct (rs !! i) as [test|] eqn:Htest; last discriminate.
      injection Hresult as <-. destruct (register_value _ _ _ _ Hregs Htest) as (z & Hz & Hrange).
      eapply TyReturnScalar; first exact Hz. by iIntros (w) "_".
  Qed.

  Corollary analyze_sound items info body r :
    predicts_count items (stored_count info) ->
    analyze mode limit family info body = Some r ->
    typed model γ δ objects aux (initial γ η x header family items (known_slot info))
      body (post r).
  Proof.
    intros Hcount. rewrite /analyze. destruct (check_scope _ _ _) eqn:Hscope; last discriminate.
    intros Hr. exact (infer_sound body 0 items info [] [] r Hscope Hcount ltac:(constructor) Hr).
  Qed.
End Typing.
