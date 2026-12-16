From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import CacheProgram CacheSurface.

(* The public API of the counted cache is unchanged. Its ledger records
   mapping captures and ordinary return occurrences separately from
   the pending error. Insertion still supplies a borrowed probe. *)
Section Profile.
  Context {S : Type} `{Countable Id}.
  Variable p : program S Id.
  Local Notation W := (world S Id).

  Definition counted_surface : surface S W Id :=
    Surface fst (item_query p) (field p) (flag p) (waiter p) (released p)
      (trimmed p) (λ _ _,None).

  Definition lookup_for := CacheSurface.lookup_for counted_surface.
  Definition reads := CacheSurface.reads counted_surface.
  Definition dict_for := @CacheSurface.dict_for W Id.
  Definition dictionaries := CacheSurface.dictionaries p counted_surface.
  Definition fields_for := @CacheSurface.fields_for W Id.
  Definition fields := CacheSurface.fields p counted_surface.
  Definition strings_for := @CacheSurface.strings_for W Id.
  Definition codecs_for := @CacheSurface.codecs_for W Id.
  Definition modules_for := CacheSurface.modules_for p counted_surface.
  Definition modules := CacheSurface.modules p counted_surface.
  Definition cache_for := CacheSurface.cache_for p counted_surface.
  Definition profile := CacheSurface.profile p counted_surface.
End Profile.
