From Stdlib Require Import Strings.Ascii Strings.String.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.CAPI Require Import Binary CString Stack.
From SnakeEyes.CPython Require Import IndexError.

Local Open Scope string_scope.

Definition assignment_message : list Z :=
  (λ c, Z.of_N (Ascii.N_of_ascii c)) <$>
    String.list_ascii_of_string "list assignment index out of range".

Definition setitem_error env (msg : loc) :=
  (Call (Val (idx_set_string env)) [@{expr} use{PtrOp} (Val (idx_error_cell env));
    &(Val msg)])%E.

Section Error.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.

  (* The public function reads PyExc_IndexError after dropping the
     incoming reference. The setter receives the reentrant world and
     the checked assignment diagnostic. *)
  Definition assignment_globals env msg : iProp Σ :=
    (□ ∀ w, runtime w None -∗
      ⌜has_layout_loc (idx_error_cell env) void*⌝ ∗
      ∃ q r, idx_error_cell env ↦{q} val_of_loc (idx_exception env) ∗
        cstring_fraction msg r assignment_message ∗
        (idx_error_cell env ↦{q} val_of_loc (idx_exception env) -∗
          cstring_fraction msg r assignment_message -∗ runtime w None))%I.

  Definition assignment_setter_post env msg (post : W -> iProp Σ) : iProp Σ :=
    (□ ∀ w, runtime w None -∗
      WP call_pair (idx_set_string env) (idx_exception env) msg
        {{ _, post w }})%I.

  Lemma wp_assignment_error env msg (post : W -> iProp Σ) w :
    assignment_globals env msg -∗ assignment_setter_post env msg post -∗ runtime w None -∗
    WP setitem_error env msg {{ _, post w }}.
  Proof.
    iIntros "#Hglobals #Hset Hw".
    iDestruct ("Hglobals" with "Hw") as "[%Hl Hglobal]".
    iDestruct "Hglobal" as (q r) "(Hcell & Hmsg & Hclose)".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_deref with "Hcell");
      [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc.
    rewrite /AddrOf. iApply @wp_value. by iApply ("Hset" with "(Hclose Hcell Hmsg)").
  Qed.

  Definition assignment_setter env msg :=
    assignment_setter_post env msg (raised_index model runtime).

  Lemma wp_setitem_error env msg w :
    assignment_globals env msg -∗ assignment_setter env msg -∗ runtime w None -∗
    WP setitem_error env msg {{ _, raised_index model runtime w }}.
  Proof. by apply wp_assignment_error. Qed.
End Error.
