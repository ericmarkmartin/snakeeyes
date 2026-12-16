From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Text TupleView ParseArgs ParseKeywords
  ArgumentSlots KeywordCode KeywordFormat KeywordFlow KeywordRun KeywordEdit KeywordHeap.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase Realization CursorState
  ArgumentSlots ArgumentCursor StateStep KeywordCode KeywordFlow KeywordRun KeywordHeap
  KeywordEdit KeywordAPI.

Local Notation address := (option gname).
Local Notation word := (λ saved : scene * nat, Some saved.2).
Local Notation positional := (λ x, x = first).
Local Notation logical := (parameters (option nat) text (list text) unit address).

(* The header reads the tuple from the shared graph. Only the number
   of dictionary entries is captured before any comparisons. *)
Definition view w t kw xs n :=
  t = tuple /\ kw = Some dictionary /\ read_tuple (heap w) t = Some xs /\
  n = length (rows (behavior w) (compared w)).

Definition inspect (arg : logical) w : code nat :=
  let '(h,k,f,ns,_,_) := arg in
  match h ≫= read_tuple (heap w),k,KeywordFormat.read f with
  | Some xs,Some d,Some p =>
      if Nat.eqb d dictionary then compile p ns xs (length (rows (behavior w) (compared w)))
      else Error (Problem NeedDictionary)
  | _,_,_ => Error (Problem WrongCount)
  end.

Lemma inspect_exact w p bytes names t kw xs n ps :
  matches p bytes -> view w t kw xs n ->
  inspect (Some t,kw,bytes,names,tt,ps) w = compile p names xs n.
Proof.
  intros Hbytes (-> & -> & Htuple & ->). rewrite /inspect (read_matches _ _ Hbytes).
  change (Some tuple ≫= read_tuple (heap w)) with (read_tuple (heap w) tuple).
  by rewrite Htuple.
Qed.

Lemma valid_initial mode bytes :
  matches (shape mode) bytes ->
  valid view (length (labels mode)) (initial mode) (shape mode) bytes (labels mode)
    tuple (Some dictionary) [first] (count mode).
Proof.
  intros H. split; first done. split; first apply valid_labels.
  split; first by destruct mode; unfold arity,ParseArgs.positional; simpl; lia. split; first by destruct mode.
  split; first done. split; first done. split; first apply tuple_source. done.
Qed.

Section Read.
  Context `{!objectsG Σ nat, !ghost_varG Σ (scene * phase), !ghost_varG Σ (cursor_cell nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation free := (runtime γ η).
  Local Notation ref := (root γ).
  Local Notation label := (λ (f bytes : text), ⌜f = bytes⌝%I : iProp Σ).
  Local Notation labels := (λ (ns names : list text), ⌜ns = names⌝%I : iProp Σ).
  Local Notation direct := (λ (_ : unit) (_ : list address), emp%I : iProp Σ).
  Definition reference (h x : option nat) := (⌜h = x⌝ ∗ accepted_ref ref x)%I.
  Definition header_reader (state : scene -> option nat -> iProp Σ) :=
    step (λ _ w, state w None) inspect (λ _ w, state w None).
  Definition reader := header_reader free.
  Definition entry := implementation reader (λ _ _, interpreter γ η).

  Lemma read_header_spec state n :
    ⊢ reads view state reference label labels direct (header_reader state) n.
  Proof.
    iIntros "!>" (h k f ns a ps p bytes names t kw w xs count Hvalid)
      "([-> Ht] & [-> Hkw] & -> & -> & _) Hw".
    destruct Hvalid as [(Hbytes & _ & _ & _ & Hview) _]. destruct a.
    iExists w. iFrame "Hw". iIntros "Hw". iSplit; last by iFrame.
    by iPureIntro; apply inspect_exact.
  Qed.

  Lemma read_spec n :
    ⊢ reads view free reference label labels direct reader n.
  Proof. apply read_header_spec. Qed.

  Lemma entry_real : realizable entry.
  Proof.
    apply realize_implementation.
    - apply realize_step. by iIntros (arg w) "$".
    - intros h k. apply machine_available, services_ready.
  Qed.

  Local Notation spec := (dynamic_spec view (λ _ _,as_operations model)
    free handle word reference label labels).

  Theorem graph_spec (m : machine scene nat nat) state occupied n :
    ⊢ dynamic_spec view (λ _ _,as_operations m) state handle word reference label labels direct n
      (KeywordAPI.implementation (header_reader state)
        (λ _ _,KeywordRun.implementation m state handle word occupied positional)).
  Proof.
    iApply (implement_dynamic view _ state _ _ _ _ _ _ (header_reader state) _
      occupied positional n with "[] []"); first iApply read_header_spec.
    iIntros "!>" (h k w t kw xs count Hview). iSplit; last iApply implementation_spec.
    destruct Hview as (-> & _ & Htuple & _). rewrite tuple_source in Htuple.
    injection Htuple as <-. iPureIntro. by repeat constructor.
  Qed.

  Theorem entry_spec n : ⊢ spec direct n entry.
  Proof. apply graph_spec. Qed.

  Context `{!ghost_varG Σ (cursor_cell (list address))}.
  Definition cursor_entry := copied snapshot entry.
  Lemma cursor_real : realizable cursor_entry.
  Proof. apply realize_copied; [apply realize_read|apply entry_real]. Qed.

  Theorem cursor_spec n : ⊢ spec active n cursor_entry.
  Proof.
    iApply (implement_cursor snapshot entry _ _ _ _ _ _ _ _ _ _ with "[] []"); last iApply entry_spec.
    iIntros "!>" (a ps) "Ha". iApply (read_at _ a ps _ with "Ha"). by iIntros "$".
  Qed.

  (* A non-string key may satisfy a lookup. The reader and the cursor
     copy participate in the same execution as the comparisons. *)
  Theorem run_alias_cursor c p q (a b : option nat) bytes :
    matches (shape Alias) bytes ->
    ref tuple -∗ ref dictionary -∗ active c [p;q] -∗
    handle p a -∗ handle q b -∗ free (initial Alias) None -∗
    run cursor_entry (Some tuple,Some dictionary,bytes,KeywordEdit.labels Alias,c,[p;q])
      (λ answer, ⌜answer = Returned tt⌝ ∗ ref tuple ∗ ref dictionary ∗
        active c [p;q] ∗ handle p (Some first) ∗ handle q (Some early) ∗
        free (finished Alias) None)%I.
  Proof.
    iIntros (Hbytes) "Ht Hd Hc Hp Hq Hw". iPoseProof (cursor_spec 2) as "#Hentry".
    iPoseProof ("Hentry" $! (Some tuple) (Some dictionary) bytes (KeywordEdit.labels Alias)
      c [p;q] [a;b] (shape Alias) bytes (KeywordEdit.labels Alias) tuple (Some dictionary)
      (initial Alias) [first] (count Alias) with "[] [Ht Hd Hc] [Hp Hq] Hw") as "H";
      [iPureIntro; split; [by apply valid_initial | done] | by iFrame | by iFrame |].
    iApply (run_wand with "H"). iIntros (answer) "[([_ Ht] & [_ Hd] & _ & _ & Hc) H]".
    iDestruct "H" as (r after [Hstep <-]) "[Hw Hps]".
    destruct (outcome Alias r after Hstep) as [Hresult ->].
    iEval (rewrite (patch_erased Some _ r) Hresult) in "Hps".
    have Hstatus : status r = Returned tt by exact (f_equal status Hresult).
    rewrite Hstatus. iDestruct "Hps" as "(Hp & Hq & _)". by iFrame.
  Qed.

  Corollary copied_alias_cursor c p q (a b : option nat) bytes :
    matches (shape Alias) bytes ->
    ref tuple -∗ ref dictionary -∗ active c [p;q] -∗
    handle p a -∗ handle q b -∗ free (initial Alias) None ==∗
    ref tuple ∗ ref dictionary ∗ active c [p;q] ∗
    handle p (Some first) ∗ handle q (Some early) ∗ free (finished Alias) None.
  Proof.
    iIntros (Hbytes) "Ht Hd Hc Hp Hq Hw".
    iPoseProof (run_alias_cursor c p q a b bytes Hbytes with "Ht Hd Hc Hp Hq Hw") as "H".
    by iMod (cursor_real _ _ with "H") as (answer) "[_ $]".
  Qed.
End Read.
