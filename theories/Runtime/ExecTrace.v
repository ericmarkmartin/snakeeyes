From Stdlib Require Import List Lia ssreflect.
From stdpp Require Import gmultiset list.
From SnakeEyes.Runtime Require Import Result Effects CacheProgram ModuleMetadata
  ExecProgram ExecAgreement ExecScene.
Require SnakeEyes.Runtime.CacheScene.
Import ListNotations.

Definition outcome k := match k with
  | CheckError | WriteError | CodeError | Reinstated => Raised initial_error
  | CleanupError => Raised bad_delete
  | BootstrapError | FixupError => Raised bad_metadata
  | Deleted => Raised not_found
  | DroppedResult | AfterLookup => Returned replace
  | Aliased => Returned key
  | _ => Returned module_id
  end.

Definition prepared k :=
  [Probe table key] ++
  (match k with Create => [Allocate key;Insert table key module_id] | _ => [] end) ++
  [Contains dict] ++
  (match k with Present | CheckError => [] | _ => [SetBuiltins dict] end).

Definition adjusted k := match k with
  | Aliased => Fixup (dict,key,key,Some key,external)
  | _ => Fixup (dict,key,old_path,None,external)
  end.

Definition evaluated k :=
  [Drop fixed None;Evaluate code dict] ++
  (match k with
   | CodeError | Reinstated => [Remove table key]
   | _ => [Drop (match k with Aliased => key | AfterLookup => fixed | _ => temporary end) None;
           Probe table key;Drop table None] ++
           (match k with Deleted => [Diagnose key] | _ => [] end)
   end).

Definition attempted k :=
  [Drop module_id None;Resolve] ++
  (match k with
   | BootstrapError => []
   | FixupError => [adjusted k;Drop external (Some bad_metadata)]
   | _ => [adjusted k;Drop external None] ++ evaluated k
   end) ++ [Drop dict (pending (outcome k))].

Definition trace k := prepared k ++
  match k with
  | CheckError | WriteError => [Remove table key;Drop module_id (Some initial_error)]
  | CleanupError => [Remove table key;Combine initial_error bad_delete;
                     Drop module_id (Some bad_delete)]
  | _ => attempted k
  end.

Definition last_slot k := match k with
  | CheckError | WriteError | CodeError | Deleted | AfterLookup => CacheScene.Missing
  | Reinstated | DroppedResult => CacheScene.New
  | Aliased => CacheScene.Key
  | _ => CacheScene.Old
  end.
Definition built k := match k with
  | CheckError | WriteError | CleanupError => false
  | _ => true
  end.
Definition final k := Stage k (last_slot k) true (built k) (built k) (trace k).

Theorem recorded k :
  ExecProgram.run operations (argument k) (start k) = (outcome k,final k).
Proof. destruct k; by vm_compute. Qed.

Theorem counted k rs out t :
  execute (ExecProgram.counted operations) (argument k) (start k,rs) out t ↔
    out = outcome k ∧ t = (final k,register rs (issued Some (outcome k))).
Proof. apply exact_counted; [exact initializes|exact readable|apply recorded]. Qed.

(* The state seen by fixup already says new_path. The argument was
   chosen earlier, when the code object's filename was old_path. *)
Corollary path_snapshot :
  ExecProgram.file operations (final Present) code = new_path ∧
  In (Fixup (dict,key,old_path,None,external)) (history (final Present)) ∧
  ¬ In (Fixup (dict,key,new_path,None,external)) (history (final Present)).
Proof. split; first done. cbn. intuition discriminate. Qed.

Corollary late_read :
  outcome DroppedResult = Returned replace ∧
  outcome AfterLookup = Returned replace ∧
  slot (final AfterLookup) = CacheScene.Missing ∧
  outcome Reinstated = Raised initial_error ∧
  slot (final Reinstated) = CacheScene.New.
Proof. done. Qed.

(* The name, source, cached path and returned reference denote one
   identity, but there are four distinct root occurrences. *)
Corollary alias_credit rs out t :
  execute (ExecProgram.counted operations) (argument Aliased)
    (start Aliased,rs ⊎ {[+ key +]} ⊎ {[+ key +]} ⊎ {[+ key +]}) out t ->
  out = Returned key ∧ multiplicity key t.2 = multiplicity key rs + 4.
Proof.
  rewrite counted. intros [-> ->]. split; first done.
  change (multiplicity key (rs ⊎ {[+ key +]} ⊎ {[+ key +]} ⊎ {[+ key +]} ⊎ {[+ key +]}) =
    multiplicity key rs + 4).
  rewrite !multiplicity_disj_union !multiplicity_singleton_eq. lia.
Qed.
