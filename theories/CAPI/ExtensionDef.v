From caesium Require Import proofmode.
From iris.base_logic.lib Require Import invariants.
From SnakeEyes.Runtime Require Import ModuleDef MethodDef StateModules ExtensionDef.
From SnakeEyes.Iris Require Import StaticStorage.
From SnakeEyes.CAPI Require Import CString MethodDef StateModules.
Local Open Scope Z_scope.

(* The callback obligation can connect each abstract code identity
   to a concrete entry point and its reentrant calling convention. *)
Record profile (Σ : gFunctors) (Fn : Type) := {
  storage : namespace;
  address : Fn -> loc;
  method_code : method_def Fn -> iProp Σ;
  callbacks : loc -> description Fn -> iProp Σ
}.
Arguments storage {Σ Fn} _.
Arguments address {Σ Fn} _.
Arguments method_code {Σ Fn} _.
Arguments callbacks {Σ Fn} _.

Section Declaration.
  Context `{!refinedcG Σ} {Fn : Type}.
  Variable env : profile Σ Fn.
  Let N := storage env.

  Definition ptr p v := pinned N (λ q, pointer p q v).
  Definition integer_at p it n := pinned N (λ q, integer p q it n).

  Lemma publish_pointer p q v : pointer p q v ={⊤}=∗ ptr p v.
  Proof. apply (pin_storage N (λ q, pointer p q v) q). Qed.

  Lemma publish_integer p q it n : integer p q it n ={⊤}=∗ integer_at p it n.
  Proof. apply (pin_storage N (λ q, integer p q it n) q). Qed.

  Definition function_ptr p f : iProp Σ :=
    (⌜(address env f).2 ≠ 0⌝ ∗ ptr p (address env f))%I.

  Definition optional_function p f : iProp Σ :=
    match f with None => ptr p NULL_loc | Some code => function_ptr p code end.

  (* These words are small integer constants cast to void *. Comparing
     their numerical values does not confer access to any allocation. *)
  Definition constant p n : iProp Σ :=
    (∃ v : loc, ⌜v.2 = n ∧ (n = 0 -> v = NULL_loc)⌝ ∗ ptr p v)%I.

  Definition payload p (entry : slot Fn) : iProp Σ :=
    match entry with
    | Create fn | Execute fn => function_ptr p fn
    | Interpreters mode =>
        constant p (match mode with MainOnly => 0 | SharedGIL => 1 | PerInterpreterGIL => 2 end)
    | UsesGIL yes => constant p (if yes then 0 else 1)
    | Unknown _ => emp%I
    end.

  Fixpoint slot_table (p : loc) (entries : list (slot Fn)) : iProp Σ :=
    (⌜p.2 ≠ 0⌝ ∗ loc_in_bounds p 16 ∗
      match entries with
      | [] => integer_at p i32 0
      | e :: rest =>
          ⌜valid_slot e⌝ ∗ integer_at p i32 (tag e) ∗ payload (p +ₗ 8) e ∗
          slot_table (p +ₗ 16) rest
      end)%I.

  Definition slot_storage p entries : iProp Σ :=
    match entries with
    | None => ⌜p = NULL_loc⌝%I
    | Some es => slot_table p es
    end.

  Definition method_storage p methods : iProp Σ :=
    match methods with
    | None => ⌜p = NULL_loc⌝%I
    | Some ds => table N (address env) (method_code env) p ds
    end.

  Definition static_doc p bytes : iProp Σ :=
    match bytes with
    | None => ⌜p = NULL_loc⌝%I
    | Some data => pinned N (λ q, cstring_fraction p q data)
    end.

  (* The mutable base is supplied separately by the caller. All fields
     below it stay available to the runtime after creation returns. *)
  Definition declaration (d : loc) (desc : description Fn) : iProp Σ :=
    (∃ n docptr defs es,
      ⌜d.2 ≠ 0⌝ ∗ loc_in_bounds d 104 ∗
      ptr (d +ₗ 40) n ∗ pinned N (λ q, cstring_fraction n q (name desc)) ∗
      ptr (d +ₗ 48) docptr ∗ static_doc docptr (doc desc) ∗
      integer_at (d +ₗ 56) ssize_t (size desc) ∗
      ptr (d +ₗ 64) defs ∗ method_storage defs (methods desc) ∗
      ptr (d +ₗ 72) es ∗ slot_storage es (slots desc) ∗
      optional_function (d +ₗ 80) (traverse desc) ∗
      optional_function (d +ₗ 88) (clear desc) ∗
      optional_function (d +ₗ 96) (free desc) ∗
      □ callbacks env d desc)%I.

  Global Instance slot_table_persistent p es : Persistent (slot_table p es).
  Proof.
    induction es as [|e rest IH] in p |- *; simpl; [apply _|].
    destruct e; simpl; apply _.
  Qed.

  Global Instance slot_storage_persistent p es : Persistent (slot_storage p es).
  Proof. destruct es; simpl; apply _. Qed.
  Global Instance method_storage_persistent p ds : Persistent (method_storage p ds).
  Proof. destruct ds; simpl; apply _. Qed.
  Global Instance static_doc_persistent p data : Persistent (static_doc p data).
  Proof. destruct data; simpl; apply _. Qed.
  Global Instance optional_function_persistent p f : Persistent (optional_function p f).
  Proof. destruct f; simpl; apply _. Qed.
  Global Instance declaration_persistent d desc : Persistent (declaration d desc).
  Proof. rewrite /declaration. apply _. Qed.

  Lemma published_slots {W O E} (m : extensions W O loc Fn E) (r : registry W O loc E) d :
    ids r = numbers m ->
    declaration d (body m d) -∗ slots_for r (Some N) d.
  Proof.
    iIntros (Hids) "H". iDestruct "H" as (n docptr defs es)
      "(_ & _ & _ & _ & _ & _ & _ & _ & _ & Hptr & Hes & _)".
    rewrite /slots_for Hids slot_consistent. iExists es. iFrame "Hptr".
    destruct (slots (body m d)) as [entries|]; last done.
    destruct entries; simpl; by iDestruct "Hes" as "[$ _]".
  Qed.
End Declaration.
