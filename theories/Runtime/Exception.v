(* Releasing the indicator's reference may invoke finalizers. The runtime
   supplies the observable effects of that release, including re-entry. *)
Definition clear_effect {World Exception : Type}
    (release : Exception -> World -> World -> Prop)
    (err : option Exception) (before after : World) : Prop :=
  match err with
  | None => after = before
  | Some e => release e before after
  end.
