From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text ParseArgs ParseUnits ParseSimple.
From SnakeEyes.Iris Require Import Contract ParseUnits ParseSimple.

(* A unit can compute an answer, possibly invoking user code, before
   storing it. The destination is framed across the computation.
   Dispatch information is logical and need not occupy a memory cell. *)
Section Store.
  Context {Σ : gFunctors} {W O A Y E H D F : Type}.
  Variable kind : D -> A.
  Variable original : D -> iProp Σ.
  Variable initialized : D -> Y -> iProp Σ.

  Definition destination a d (state : cell_state Y) :=
    (⌜kind d = a⌝ ∗
      match state with
      | Unchanged | Refused => original d
      | Stored y => initialized d y
      | Disposed _ => False
      end)%I.

  Variable compute : A -> binding Σ H (api_result Y E).
  Variable write : binding Σ (D * Y) unit.

  Definition compute_store : binding Σ (D * H) (api_result Y E).
  Proof.
    refine {| run := λ a Φ, run (compute (kind a.1)) a.2 (λ r,
      match r with
      | Returned y => run write (a.1,y) (λ _, Φ r)
      | Raised _ => Φ r
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros ([y|e]) "H"; last by iApply "Hk".
    iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Variable step : A -> O -> effect W Y E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable supported : A -> Prop.

  Definition compute_spec :=
    (□ ∀ a, ⌜supported a⌝ -∗ unary_spec runtime receiver (step a) (compute a))%I.

  Definition store_spec :=
    (□ ∀ d y x w after, ⌜step (kind d) x w (Returned y) after⌝ -∗
      original d -∗ run write (d,y) (λ _, initialized d y))%I.

  Lemma get_by_store :
    (forall d, original d -∗ ⌜supported (kind d)⌝ ∗ original d) ->
    compute_spec -∗ store_spec -∗
    get_spec compute_store step runtime receiver destination.
  Proof.
    iIntros (Hkind) "#Hcompute #Hwrite !>". iIntros (d h a x w) "[<- Hd] Hx Hw".
    iDestruct (Hkind with "Hd") as "[%Hsupported Hd]".
    iApply (run_unary runtime receiver (step (kind d)) (compute (kind d))
      with "(Hcompute [//]) Hx Hw").
    iIntros ([y|e] after Hstep) "Hx Hw".
    - iPoseProof ("Hwrite" $! d y x w after with "[//] Hd") as "H".
      iApply (run_wand with "H"). iIntros (_) "Hd".
      iExists after. rewrite /destination /=. by iFrame.
    - iExists after. rewrite /destination /=. by iFrame.
  Qed.

  Variable args : parser W O E.
  Variable spell : A -> text.
  Variable name : F -> text -> iProp Σ.
  Local Notation model := (simple args spell step).

  Theorem implement_stores n start :
    (forall d, original d -∗ ⌜supported (kind d)⌝ ∗ original d) ->
    start_spec model runtime receiver name n start -∗
    compute_spec -∗ store_spec -∗
    tuple_spec model runtime receiver destination name n
      (tuple_binding (keep_binding compute_store) no_cleanup start).
  Proof.
    iIntros (Hkind) "Hs Hcompute Hstore". iApply (implement_simple with "Hs").
    by iApply (get_by_store with "Hcompute Hstore").
  Qed.
End Store.
