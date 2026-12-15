From iris.base_logic.lib Require Import ghost_map invariants.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects ObjectTable MethodDef CFunctions FunctionStorage.
From SnakeEyes.Iris Require Import Ownership CFunctions.
From SnakeEyes.CAPI Require Import Binary Reference MethodDef CFunctions.
From SnakeEyes.CPython Require Import ReferenceCounts CFunctionFrame CFunctionCheck
  CFunctionClients CFunctionHeap CFunctionInstall CFunctionOpen CFunctionStorage
  CFunctionOrdinary VectorFields VectorBuiltin
  CheckCallFrame BuiltinVectorFrame BuiltinEcho RecursionOverflow BuiltinBudget BuiltinRepeat.
From SnakeEyes.Examples.CFunctions Require Import Code.

Local Open Scope Z_scope.

Section Creation.
  Context {Fn E : Type} `{Countable Id, !refinedcG Σ, !objectsG Σ Id,
    !ghost_mapG Σ Id (builtin Id Fn)}.
  Local Notation W := (function_world Id Fn).
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable ordinary method : Id.
  Variable header : loc -> iProp Σ.
  Variable N : namespace.
  Variable address : Fn -> loc.
  Variable retain : loc.
  Variable class : E -> loc.
  Variable tls t : loc.
  Variable extra : option E -> iProp Σ.
  Variable env : builtin_vector_symbols.
  Variable q : Qp.
  Variable n : Z.
  Variable rec : recursion_symbols.
  Variable vector : vector_symbols.
  Variable checker : check_symbols.

  Local Notation class_of := (@builtin_class Id Fn ordinary method).
  Local Notation rest := (echo_outer class tls t extra env q n).
  Local Notation runtime := (function_runtime γ η ptr outside rest class_of).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation ref := (reference receiver).
  Local Notation registered := (echo_code address retain).
  Local Notation code := (echo_caller_code tls env retain vector checker).

  Variable outer : option E -> iProp Σ.
  Variable untracked : W -> convention -> loc -> iProp Σ.
  Variable no_memory : W -> E -> W -> Prop.
  Variable invalid : method_def Fn -> invalid_method -> W -> E -> W -> Prop.
  Variable wrong : Id -> W -> E -> W -> Prop.
  Local Notation record := (describe class_of).
  Local Notation create_runtime := (function_runtime γ η ptr outside outer class_of).
  Local Notation ready := (echo_ready γ η ptr ordinary method header N address retain).

  Variable P : iProp Σ.
  Definition repeat_resources : iProp Σ :=
    (outer None -∗ P -∗ rest None ∗ (rest None -∗ outer None ∗ P))%I.

  Definition repeated_result count call e bits a b p y w v : iProp Σ :=
    (method_entry N address registered (arg_def a) (definition b) ∗ method_inputs receiver a b ∗
      ((⌜v = val_of_loc NULL_loc⌝ ∗ builtin_vector_class e OneArg bits ∗ ref p y ∗ P ∗
        ∃ err after, ⌜no_memory w err after⌝ ∗ create_runtime after (Some err)) ∨
       (∃ x, ⌜v = val_of_loc (ptr x) ∧ table_heap w !! x = None ∧ record_valid (table_heap w) (record b)⌝ ∗
        let next := install_row record w x b in
        echo_calls ptr count call (ptr x) p y
          (([∗ list] item ∈ replicate count y, root γ item) ∗
           ready e bits (ptr x) x b next ∗ ref p y ∗ create_runtime next None ∗ P))))%I.

  (* Creation may consume a one-use allocator or fail. The continuation
     chooses the Stable ABI client or native one-argument entry and an
     arbitrary finite number of calls on the returned object. *)
  Theorem wp_create_repeat count vector_api call e bits ctor api slot fn dp h m d share self module p y w :
    echo_symbols_agree env rec vector -> 0 <= n <= max_int i32 ->
    convention_of (method_flags d) = Some OneArg ->
    one_argument e = fn_loc slot -> address (method_code d) = fn_loc fn ->
    fntbl_entry ctor (impl_client_method api) -∗ ordinary_entries e api -∗
    new_storage_once (implementation class_of no_memory invalid wrong) create_runtime untracked e
      (Builtin d self module None) OneArg w -∗
    track_storage create_runtime untracked (tracked_function ptr outside class_of header e) e -∗
    repeat_resources -∗ P -∗ code vector_api call slot -∗ echo_recursion_code rec -∗
    builtin_vector_class e OneArg bits -∗
    fntbl_entry (address (method_code d)) (impl_client_echo retain) -∗
    method_fields address dp d share -∗ live_argument receiver h self -∗
    live_argument receiver m module -∗ ref p y -∗
    WP creation_call WithClass ctor (dp,h,m,NULL_loc)
      {{ repeated_result count call e bits (MethodArgs dp h m NULL_loc)
          (Builtin d self module None) p y w }}.
  Proof.
    iIntros (Hnames Hn Hkind Hslot Hfn)
      "Hctor Hentries Hnew Htrack Hrest HP Hcode Hrec Hclass #Hecho Hfields Hself Hmodule Hy".
    set a := MethodArgs dp h m NULL_loc. set b := Builtin d self module None.
    have Hcheck : method_check b = Accepted OneArg by rewrite /method_check /check_method /b /= Hkind.
    iMod (publish_method N address registered dp d share with "Hfields []") as "#Hentry"; first by iModIntro.
    iPoseProof (wp_ordinary_client_once γ η ptr outside outer ordinary method header untracked N address
      registered no_memory invalid wrong e ctor api a b OneArg w Hcheck eq_refl
      with "Hctor Hentries Hnew Htrack Hentry [$Hself $Hmodule]") as "Hcreate"; first done.
    iApply (wp_wand with "Hcreate"). iIntros (v) "[Hinputs [Herr|Hsuccess]]".
    - iFrame "Hentry Hinputs". iLeft. iFrame "Hclass Hy HP". done.
    - iDestruct "Hsuccess" as (x [-> [Hfresh Hvalid]]) "[Howned Hw]".
      iFrame "Hentry Hinputs". iRight. iExists x. iSplit; first done.
      have Hrow : rows (install_row record w x b) !! x = Some b by simpl; rewrite lookup_insert_eq.
      have Hordinary : convention_of (flags b) ≠ Some DefiningClass by rewrite /flags /b /= Hkind.
      iDestruct (open_callable_function γ η ptr outside outer class_of header N address registered
        e _ (ptr x) x b Hrow Hordinary with "Howned Hw") as "[(%c & Hready) Hw]".
      iAssert (⌜c = OneArg⌝)%I as %->.
      { iDestruct "Hready" as "[%Hdata _]". iPureIntro.
        destruct Hdata as [Hc _]. rewrite /flags /b /= Hkind in Hc. congruence. }
      iDestruct "Hw" as (roots) "(Htable & Hcounts & Houter)".
      iDestruct ("Hrest" with "Houter HP") as "[Hinner Hrestore]".
      iAssert (runtime (install_row record w x b) None)
        with "[Htable Hcounts Hinner]" as "Hw"; first by iExists roots; iFrame.
      iPoseProof (wp_repeat_echo γ η ptr outside ordinary method header N address retain
        class tls t extra env q n rec vector checker count vector_api call e slot fn bits
        (ptr x) x b p y _ Hnames Hn Hslot Hfn with "Hcode Hrec [$Hclass $Hready] Hy Hw") as "Hcalls".
      iApply (echo_calls_wand with "Hcalls"). iIntros "($ & $ & $ & Hw)".
      iDestruct "Hw" as (more) "(Htable & Hcounts & Hinner)".
      iDestruct ("Hrestore" with "Hinner") as "[Houter $]". iExists more. by iFrame.
  Qed.
End Creation.
