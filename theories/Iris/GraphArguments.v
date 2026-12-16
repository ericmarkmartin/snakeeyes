From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Text Indexed TupleView GraphTuple
  ParseArgs ObjectFormat ArgumentSlots GraphArguments.
From SnakeEyes.Iris Require Import Contract Ownership Argument Reference OptionalObject GraphRead
  GraphHandles GraphIndicator GraphRoots CountedGraph Realization RealizeEffects
  ParseArgs CursorState ArgumentSlots Positional.

Section Implementation.
  Context `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (option Id),
    !ghost_varG Σ (cursor_cell Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable system typ : Id.
  Local Notation address := (option gname).
  Local Notation word := (option Id).
  Local Notation slots := (cells (handle (O:=Id))).
  Local Notation model := (arguments system typ).
  Local Notation inspect_args := (inspect system typ).

  Definition reserve (_ : object_heap Id) := (root γ system ∗ root γ typ)%I.
  Definition argument_runtime := indicator_runtime γ η id reserve.
  Definition counted := counted_state γ η id reserve.
  Definition reference (h arg : word) := graph_reference γ arg h.
  Definition label {T : Type} (actual bytes : T) : iProp Σ := ⌜actual = bytes⌝%I.
  Definition outputs := storage (handle (O:=Id)) Some live.
  Definition worker := program (graph_read γ inspect_args) store_word (graph_raise γ η) Some.

  Lemma realize_worker : realizable worker.
  Proof. apply realize_program; [apply Realization.realize_read|apply realize_word|apply realize_raise]. Qed.

  Lemma open_count h :
    argument_runtime h None -∗ ∃ rs, counted h rs None.
  Proof.
    iIntros "[Hg [Hv Hr]]". iDestruct "Hg" as (rs) "[Hs He]".
    iExists rs. by iFrame.
  Qed.
  Lemma supplied_arg h rs arg :
    counted h rs None -∗ reference arg arg -∗ ⌜supplied h arg⌝.
  Proof.
    rewrite /reference reference_exact. destruct arg as [x|]; last by iIntros.
    iIntros "[Hs _] [_ Hx]". by iApply (root_live with "Hs Hx").
  Qed.

  Section Destinations.
  Context {P V : Type}.
  Variable cell : P -> V -> iProp Σ.
  Variable encode : Id -> V.
  Variable put : binding Σ (P * V) unit.
  Local Notation words := (cells cell).
  Definition port := program (graph_read γ inspect_args) put (graph_raise γ η) encode.

  (* A successful borrow changes no root counts, including duplicated
     arguments. A failure acquires exactly one new indicator root. *)
  Lemma counted_words h rs req ps old r :
    inspect_args h req = Some r -> fits system typ h (length ps) r ->
    can_store cell put -∗ words ps old -∗ counted h rs None -∗ run port (req,ps) (λ out,
      ⌜out = r⌝ ∗ words ps (patch encode old (writes r)) ∗ counted h rs (pending (status r)))%I.
  Proof.
    iIntros (Hread [Hlen Hsafe]) "#Hput Hs Hw".
    iApply (run_program (graph_read γ inspect_args) put (graph_raise γ η) encode cell
      req ps old _ with "Hput Hs").
    iApply (counted_read γ η id reserve inspect_args h rs None req r _ Hread with "Hw").
    iIntros "Hw". iSplit; first done. iIntros "Hs".
    rewrite /finish. destruct (status r) as [u|e] eqn:Hstatus; first by iFrame.
    iDestruct "Hw" as "(Hg & He & [Hsys Hty])".
    have Heither := proj2 Hsafe.
    iAssert (⌜live h e⌝)%I as %Hlive.
    { destruct Heither as [-> | ->].
      - by iApply (root_live with "Hg Hsys").
      - by iApply (root_live with "Hg Hty"). }
    iApply (run_install γ η h rs e _ Hlive with "Hg He").
    iIntros "Hg He". by iFrame.
  Qed.

  Lemma report_words h req ps old r (action : object_heap Id -> report Id Id -> object_heap Id -> Prop) :
    inspect_args h req = Some r -> fits system typ h (length ps) r ->
    action h r h -> can_store cell put -∗ words ps old -∗ argument_runtime h None -∗
    run port (req,ps) (result_post argument_runtime (storage cell encode live) action h ps old).
  Proof.
    iIntros (Hread Hfits Hstep) "#Hput Hs Hw". iDestruct (open_count with "Hw") as (rs) "Hw".
    iPoseProof (counted_words h rs req ps old r Hread Hfits with "Hput Hs Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "(-> & Hs & Hw)".
    iExists h. iSplit; first done. iSplitL "Hs".
    - iSplit; first by iPureIntro; apply Hfits. iFrame "Hs".
      iPureIntro. destruct Hfits as [_ Hvalid]. destruct (status r); done.
    - by iApply (hide_count with "Hw").
  Qed.

  End Destinations.

  (* A successful borrow changes no root counts, including duplicated
     arguments. A failure acquires exactly one new indicator root. *)
  Lemma run_counted h rs req ps old r :
    inspect_args h req = Some r -> fits system typ h (length ps) r ->
    slots ps old -∗ counted h rs None -∗ run worker (req,ps) (λ out,
      ⌜out = r⌝ ∗ slots ps (patch Some old (writes r)) ∗ counted h rs (pending (status r)))%I.
  Proof.
    intros Hread Hfits.
    iApply (counted_words handle Some store_word h rs req ps old r Hread Hfits).
    iApply can_store_word.
  Qed.

  Lemma run_report h req ps old r (action : object_heap Id -> report Id Id -> object_heap Id -> Prop) :
    inspect_args h req = Some r -> fits system typ h (length ps) r ->
    action h r h -> slots ps old -∗ argument_runtime h None -∗
    run worker (req,ps) (result_post argument_runtime outputs action h ps old).
  Proof.
    intros Hread Hfits Hstep.
    iApply (report_words handle Some store_word h req ps old r action Hread Hfits Hstep).
    iApply can_store_word.
  Qed.

  Lemma reference_identity x arg : reference x arg -∗ ⌜x = arg⌝.
  Proof. rewrite /reference reference_exact. by iIntros "[$ _]". Qed.

  Lemma input_live h arg :
    reference arg arg -∗ argument_runtime h None -∗ ⌜supplied h arg⌝.
  Proof.
    iIntros "Harg Hw". iDestruct (open_count with "Hw") as (rs) "Hw".
    by iApply (supplied_arg with "Hw Harg").
  Qed.

  Definition direct (_ : unit) (_ : list address) : iProp Σ := emp%I.
  Definition parse_entry how :=
    reindex_binding worker (λ a : word * text * unit * list address,
      (Format how a.1.1.1 a.1.1.2,a.2)).
  Definition unpack_entry :=
    reindex_binding worker (λ a : word * option text * nat * nat * list address,
      (Counts a.1.1.1.1 a.1.1.2 a.1.2,a.2)).

  Lemma realize_parse how : realizable (parse_entry how).
  Proof. apply realize_reindex. apply realize_worker. Qed.
  Lemma realize_unpack : realizable unpack_entry.
  Proof. apply realize_reindex. apply realize_worker. Qed.

  Theorem parse_ok how n :
    ⊢ parse_spec model argument_runtime outputs reference label direct how n (parse_entry how).
  Proof.
    iIntros "!>" (x f u ps vs p bytes arg h (Hvalid & Hn & Hlen))
      "Hx -> _ Hs Hw".
    iDestruct (reference_identity with "Hx") as %->.
    iDestruct (current_closed γ id (indicator_state η reserve) with "Hw") as %Hclosed.
    iDestruct (input_live with "Hx Hw") as %Hlive.
    destruct (parse_answer system typ how p arg bytes h Hvalid Hclosed Hlive)
      as (r & Hr & Hfits & Haction).
    rewrite Hn -Hlen in Hfits.
    iPoseProof (run_report h (Format how arg bytes) ps vs r
      (parse model how p arg) Hr Hfits (proj2 (Haction r h) (conj eq_refl eq_refl))
      with "Hs Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H". by iFrame.
  Qed.

  Theorem unpack_ok n :
    ⊢ unpack_spec model argument_runtime outputs reference label (@eq nat) n unpack_entry.
  Proof.
    iIntros "!>" (x f lo hi ps vs t bytes min max h (-> & -> & [Hmin Hmax] & Hlen))
      "Hx -> Hs Hw".
    iDestruct (reference_identity with "Hx") as %->.
    iDestruct (current_closed γ id (indicator_state η reserve) with "Hw") as %Hclosed.
    destruct (unpack_answer system typ n t min max h Hmax Hclosed)
      as (r & Hr & Hfits & Haction). rewrite -Hlen in Hfits.
    iPoseProof (run_report h (Counts (Some t) min max) ps vs r
      (unpack_tuple model min max t) Hr Hfits (proj2 (Haction r h) (conj eq_refl eq_refl))
      with "Hs Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H". by iFrame.
  Qed.

  Theorem promote_ok :
    ⊢ promote_spec argument_runtime (@eq word) (graph_handle γ) live
      (λ _ x, x) (graph_pin γ).
  Proof. exact (graph_promote_spec γ id (indicator_state η reserve)). Qed.
End Implementation.
