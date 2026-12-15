import Mathlib.Data.Nat.Find
import TrustAnnotations

/-!
# Recursion and search: determined by their equations

`Nat.find` runs a search and `WellFounded.fix` a recursion, and Lean's core library has rewritten both.
Each is the one object with a property that says nothing of how it is computed.
-/

namespace MathlibCatalogue

/-- **`Nat.find` is the least number with the property.** -/
@[characterization "the least number with the property"]
theorem eq_natFind_iff {p : ℕ → Prop} [DecidablePred p] (H : ∃ n, p n) (m : ℕ) :
    m = Nat.find H ↔ p m ∧ ∀ n < m, ¬ p n :=
  eq_comm.trans (Nat.find_eq_iff H)

/-- **A function defined by well-founded recursion is the only solution of its equation.** -/
@[characterization "the only solution of its equation"]
theorem eq_wellFounded_fix_iff {α : Sort*} {C : α → Sort*} {r : α → α → Prop} (hwf : WellFounded r)
    (F : ∀ x, (∀ y, r y x → C y) → C x) (g : ∀ x, C x) :
    g = hwf.fix F ↔ ∀ x, g x = F x fun y _ => g y := by
  constructor
  · rintro rfl x; exact hwf.fix_eq F x
  · intro h; funext x
    induction x using hwf.induction with
    | _ x ih => rw [h, hwf.fix_eq]; exact congrArg (F x) (funext fun y => funext fun hy => ih y hy)

end MathlibCatalogue
