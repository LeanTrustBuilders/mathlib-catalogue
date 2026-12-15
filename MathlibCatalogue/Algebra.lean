import Mathlib.Algebra.Group.Action.Opposite
import TrustAnnotations

/-!
# Actions: determined by what they do
-/

open MulOpposite AddOpposite

namespace MathlibCatalogue

/-- **The opposite of a monoid acts on it by multiplication on the right.** -/
@[characterization "multiplication on the right"]
theorem eq_monoid_toOppositeMulAction_iff {α : Type*} [Monoid α] (I : MulAction αᵐᵒᵖ α) :
    I = Monoid.toOppositeMulAction ↔ ∀ (c : αᵐᵒᵖ) (x : α), I.smul c x = x * c.unop := by
  constructor
  · rintro rfl c x; rfl
  · intro h; exact MulAction.ext (funext fun c => funext fun x => h c x)

/-- **The opposite of an additive monoid acts on it by addition on the right.** -/
@[characterization "addition on the right"]
theorem eq_addMonoid_toOppositeAddAction_iff {α : Type*} [AddMonoid α] (I : AddAction αᵃᵒᵖ α) :
    I = AddMonoid.toOppositeAddAction ↔ ∀ (c : αᵃᵒᵖ) (x : α), I.vadd c x = x + c.unop := by
  constructor
  · rintro rfl c x; rfl
  · intro h; exact AddAction.ext (funext fun c => funext fun x => h c x)

end MathlibCatalogue
