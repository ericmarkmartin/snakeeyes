From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Errors Methods.
From SnakeEyes.Iris Require Import Contract Ownership.
From SnakeEyes.CAPI Require Import Binary CString.
From SnakeEyes.CPython Require Import VectorFields MethodLookupFrame SlotTpLookup
  SlotTpCallFrame SlotTpCallApi Payload ReserveFields VectorDictFrame
  PrependFrame PrependServices
  Indicator CheckCall RecursionBudget VectorDispatch MakeTpCallFrame MakeTpCallTuple
  MakeTpCallNoArgs MakeTpCallBudget MakeTpCallVector OptionalAttrFrame OptionalAttrRoute OptionalAttrCustom
  OptionalAttrExceptions OptionalAttrNoArgs.
From SnakeEyes.Palladium Require Import ExpressionFrame ExpressionOwnership ExpressionGraph
  PresenceGraph PresenceRoots PresenceResume PresenceFailure PresenceFaultRoots
  PresenceReroute PresenceRerouteSafety PresenceCallName.
From SnakeEyes.Examples.CFunctions Require Import PresenceClients
  PresenceBound PresenceFaultClient PresenceName PresenceRerouteClient PresenceSlot
  PresenceSlotClient PresenceSlotName PresenceSlotProgram PresenceSlotVector.

Local Open Scope nat_scope.

Module DispatchProgram.
  Import Watched FailedRead NameSlot.
  Section Check.
    Context `{!refinedcG Σ, !objectsG Σ nat}.
    Variable γ : object_names.
    Variable ptr : nat -> loc.
    Variable why : fault.
    Variable physical : world -> option nat -> iProp Σ.
    Local Notation policy := (tracing_policy heap reserve retirement γ).
    Local Notation frame := (protected_frame γ heap policy).
    Local Notation caller := (PresenceResume.caller true).

    Variable view : exception_view world nat nat.
    Variable kind : world -> nat -> loc.
    Variable borrow own owned : loc -> nat -> iProp Σ.
    Variable other : nat -> nat -> world -> world -> Prop.
    Variable e : attr_symbols.
    Variable lib : attr_helpers.
    Variable thread : loc.
    Variable vector : vector_symbols.

    Variable nested bare : world -> option nat -> iProp Σ.
    Variable mt : mt_symbols.
    Variable frac : Qp.
    Variable n : Z.
    Local Notation token := (cstring_fraction (mt_message mt) frac mt_context).
    Hypothesis outer_form : forall w err, physical w err ⊣⊢
      recursion_cells thread n 0 ∗ token ∗ bare w err.
    Hypothesis inner_form : forall w err, nested w err ⊣⊢
      recursion_cells thread (n - 1)%Z 0 ∗ bare w err.

    Variable pack : pp_symbols.
    Variable dict : dict_symbols.
    Variable name desc : loc -> nat -> iProp Σ.
    Variable method : loc -> method_target nat -> iProp Σ.
    Variable locate : nat -> addr.
    Variable g : required_symbols.
    Variable call prepend special feature search : loc.

    (* The dispatch and the Python type slot share the tuple singleton,
       the interpreter state, Py_TYPE and Py_DECREF. *)
    Let slot rt := (SlotCallSymbols rt (mt_dec mt) call prepend (vc_get vector) special).
    Local Notation ml := (LookupSymbols (required_maybe g) (mt_dec mt) (vc_type vector) feature search).

    Definition actions rt share tls :=
      st_actions_with (CallName.methods CallName.Direct why) CallName.missing nested name method
        kind (slot rt) g thread
        (SlotVector.callback why nested name method (slot rt) share (ptr 14)) ml tls desc locate.

    (* Only the inner vector target receives a call obligation. The C code
       passes the original name in a temporary one-element vector. *)
    Theorem evaluate check api get xdec dec target entry t cls flags box lookup
        table filename bad tls checker rt a dealloc test guards fn share current size :
      (0 <= n <= max_int i32)%Z -> attr_custom e target ->
      SlotClient.program e lib vector mt check api get xdec dec target entry tls checker -∗
      SlotClient.services why physical view kind borrow own owned other e lib thread tls -∗
      mt_tuple_entries mt a rt dealloc test -∗ mt_recursion_code mt guards -∗
      PresenceName.header (ptr 2) (ptr 14) t target cls flags -∗
      PresenceSlot.field cls fn -∗ mt_empty rt share -∗
      st_code (slot rt) g (fn_loc fn) ml tls current -∗
      pp_code vector mt dict pack prepend size -∗ var_size (empty_tuple rt) 0 -∗
      check_live nested owned -∗ actions rt share tls -∗
      (PresenceName.header (ptr 2) (ptr 14) t target cls flags -∗
        PresenceSlot.field cls fn -∗ name (ptr 14) 14) -∗
      PresenceFault.required ptr why box lookup table filename bad -∗
      frame caller initial None -∗ physical initial None -∗
      run (CPresence.entry constants check box) (ptr 2,ptr 14)
        (RerouteClient.completed γ ptr why physical table).
    Proof.
      iIntros (Hn Hcustom) "#Hprog Haccess #Htuple Hguards Hheader Hfield Hcount Hcode
        Hpack Hsize Hlive (Htls & #Hindicator & Hsearch & Hdesc & Hmiss & Hbounds & Hcall & Hdrop)
        Hloan Hservices Hinputs Hw".
      iApply (SlotProgram.evaluate γ ptr why physical view kind borrow own owned other
        e lib thread vector nested bare mt frac n outer_form inner_form CallName.Direct
        name desc method locate g call prepend special feature search check api get xdec dec
        target entry t cls flags box lookup table filename bad tls checker rt a dealloc test
        guards fn share current Hn Hcustom with
        "Hprog Haccess Htuple Hguards Hheader Hfield Hcount Hcode [-Hloan Hservices Hinputs Hw]
          Hloan Hservices Hinputs Hw").
      iFrame "Htls Hindicator Hsearch Hdesc Hmiss Hbounds Hdrop".
      iDestruct "Hprog" as "(_ & _ & _ & _ & _ & _ & _ & _ & #Hvector)".
      iDestruct "Htuple" as "(_ & _ & #Hrt & _)".
      iDestruct (link_prepend with "Hpack Hvector Hindicator Hlive") as "[Hpack Hdict]".
      iPoseProof (pp_empty_tuple with "Hrt Hsize") as "Hempty".
      by iApply (SlotVector.implement why nested name owned method (slot rt) share
        vector dict pack size thread (ptr 14) with "Hpack Hdict Hempty Hcall").
    Qed.
  End Check.
End DispatchProgram.
