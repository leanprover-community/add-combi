module

public import Mathlib.Order.Basic

public section

namespace Option

variable {α β : Type*} [LE β]

lemma elim_le_elim_iff {a b : β} {u v : α → β} :
    (fun o : Option α ↦ o.elim a u) ≤ (fun o ↦ o.elim b v) ↔ a ≤ b ∧ u ≤ v := by
  simp [Pi.le_def, Option.forall]

end Option
