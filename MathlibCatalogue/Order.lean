import Mathlib.Data.EReal.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Order.Hom.Basic
import TrustAnnotations

/-!
# Order structures: determined by their order

Mathlib builds the complete orders of `ℝ≥0∞`, `ℕ∞` and `EReal` by unfolding `WithTop` and `WithBot`, and
rewrites them often. What each is meant to be does not depend on the construction: the one complete linear
order with the order of the type, a supremum that is the least upper bound. The characterizations below
say so, each for every argument of the definition and with no other assumption (they are total), so that a
review of anything resting on these definitions can be carried across a rewriting (S3, carries).

The order each one refers to is named by its instance (`ENNReal.instPartialOrder`), not left to Lean to
find: the order found could be the one of the structure characterized, and the characterization would
then say nothing.
-/

open scoped ENNReal

namespace MathlibCatalogue

/-! ## Extensionality -/

theorem supSet_ext {α : Type*} {A B : SupSet α} (h : ∀ s, A.sSup s = B.sSup s) : A = B := by
  cases A; cases B; congr; exact funext h
theorem infSet_ext {α : Type*} {A B : InfSet α} (h : ∀ s, A.sInf s = B.sInf s) : A = B := by
  cases A; cases B; congr; exact funext h
theorem himp_ext {α : Type*} {A B : HImp α} (h : ∀ a b, A.himp a b = B.himp a b) : A = B := by
  cases A; cases B; congr; exact funext fun a => funext (h a)
theorem sdiff_ext {α : Type*} {A B : SDiff α} (h : ∀ a b, A.sdiff a b = B.sdiff a b) : A = B := by
  cases A; cases B; congr; exact funext fun a => funext (h a)
theorem compl_ext {α : Type*} {A B : Compl α} (h : ∀ a, A.compl a = B.compl a) : A = B := by
  cases A; cases B; congr; exact funext h
theorem hnot_ext {α : Type*} {A B : HNot α} (h : ∀ a, A.hnot a = B.hnot a) : A = B := by
  cases A; cases B; congr; exact funext h

/-- A complete linear order is determined by its `≤`. -/
theorem completeLinearOrder_ext {α : Type*} {A B : CompleteLinearOrder α}
    (h : ∀ x y : α, A.toLE.le x y ↔ B.toLE.le x y) : A = B := by
  have hl : A.toLattice = B.toLattice := Lattice.ext h
  have hle : A.toPartialOrder = B.toPartialOrder := PartialOrder.ext h
  have anti : ∀ x y : α, (∀ z, A.toLE.le z x ↔ A.toLE.le z y) → x = y := fun x y hz =>
    A.toPartialOrder.le_antisymm _ _ ((hz x).1 (A.toPartialOrder.le_refl x))
      ((hz y).2 (A.toPartialOrder.le_refl y))
  have anti' : ∀ x y : α, (∀ z, A.toLE.le x z ↔ A.toLE.le y z) → x = y := fun x y hz =>
    A.toPartialOrder.le_antisymm _ _ ((hz y).2 (A.toPartialOrder.le_refl y))
      ((hz x).1 (A.toPartialOrder.le_refl x))
  have hinf : ∀ a b : α, A.toLattice.inf a b = B.toLattice.inf a b := fun a b => by rw [hl]
  have hsup : ∀ a b : α, A.toLattice.sup a b = B.toLattice.sup a b := fun a b => by rw [hl]
  have hs : A.toSupSet = B.toSupSet := by
    refine supSet_ext fun s => ?_
    have ha := A.isLUB_sSup s
    have hb := B.isLUB_sSup s
    exact A.toPartialOrder.le_antisymm _ _ (ha.2 fun y hy => (h _ _).2 (hb.1 hy))
      ((h _ _).2 (hb.2 fun y hy => (h _ _).1 (ha.1 hy)))
  have hi : A.toInfSet = B.toInfSet := by
    refine infSet_ext fun s => ?_
    have ha := A.isGLB_sInf s
    have hb := B.isGLB_sInf s
    exact A.toPartialOrder.le_antisymm _ _ ((h _ _).2 (hb.2 fun y hy => (h _ _).1 (ha.1 hy)))
      (ha.2 fun y hy => (h _ _).2 (hb.1 hy))
  have ht : A.toTop = B.toTop := by
    ext; exact A.toPartialOrder.le_antisymm _ _ ((h _ _).2 (B.le_top _)) (A.le_top _)
  have hb : A.toBot = B.toBot := by
    ext; exact A.toPartialOrder.le_antisymm _ _ (A.bot_le _) ((h _ _).2 (B.bot_le _))
  have hbot : A.bot = B.bot := by rw [hb]
  have htop : A.top = B.top := by rw [ht]
  have hhimp : A.toHImp = B.toHImp := by
    refine himp_ext fun a b => ?_; refine anti _ _ fun z => ?_
    rw [A.le_himp_iff, h z, B.le_himp_iff, ← h]
    exact iff_of_eq (congrArg (fun t => A.toLE.le t b) (hinf z a))
  have hsd : A.toSDiff = B.toSDiff := by
    refine sdiff_ext fun a b => ?_; refine anti' _ _ fun z => ?_
    rw [A.sdiff_le_iff, h _ z, B.sdiff_le_iff, ← h]
    exact iff_of_eq (congrArg (fun t => A.toLE.le a t) (hsup b z))
  have hcompl : A.toCompl = B.toCompl := by
    refine compl_ext fun a => ?_
    have h1 := A.himp_bot a
    have h2 := B.himp_bot a
    rw [← h1, ← h2, hbot, hhimp]
  have hhnot : A.toHNot = B.toHNot := by
    refine hnot_ext fun a => ?_
    have h1 := A.top_sdiff a
    have h2 := B.top_sdiff a
    rw [← h1, ← h2, htop, hsd]
  have hlin : @CompleteLinearOrder.toLinearOrder α A = @CompleteLinearOrder.toLinearOrder α B :=
    LinearOrder.ext h
  have hord : A.toOrd = B.toOrd := congrArg (fun L : LinearOrder α => L.toOrd) hlin
  rcases A with @⟨⟨⟩, ⟨⟩⟩
  rcases B with @⟨⟨⟩, ⟨⟩⟩
  cases hl; cases hs; cases hi; cases hhimp; cases hsd; cases hcompl
  cases hhnot; cases hord
  have e : ∀ x y : BoundedOrder α, x = y := fun x y => Subsingleton.elim x y
  congr
  all_goals first | exact e _ _ | exact Subsingleton.elim _ _ | exact proof_irrel_heq _ _

/-! ## The complete orders -/

/-- **`ℝ≥0∞`'s complete linear order is the only one with its `≤`.** -/
@[characterization "the only complete linear order with the ≤ of ℝ≥0∞"]
theorem eq_ennreal_completeLinearOrder_iff (I : CompleteLinearOrder ℝ≥0∞) :
    I = ENNReal.instCompleteLinearOrder ↔
      ∀ x y, I.toLE.le x y ↔ ENNReal.instPartialOrder.toLE.le x y :=
  ⟨fun h => by subst h; exact fun _ _ => Iff.rfl, fun h => completeLinearOrder_ext h⟩

/-- **`EReal`'s complete linear order is the only one with its `≤`.** -/
@[characterization "the only complete linear order with the ≤ of EReal"]
theorem eq_ereal_completeLinearOrder_iff (I : CompleteLinearOrder EReal) :
    I = instCompleteLinearOrderEReal ↔
      ∀ x y, I.toLE.le x y ↔ instPartialOrderEReal.toLE.le x y :=
  ⟨fun h => by subst h; exact fun _ _ => Iff.rfl, fun h => completeLinearOrder_ext h⟩

/-- **`ℕ∞`'s complete linear order is the only one with the `≤` of `WithTop ℕ`**, which `ℕ∞` is. -/
@[characterization "the only complete linear order with the ≤ of WithTop ℕ, which ℕ∞ is"]
theorem eq_enat_completeLinearOrder_iff (I : CompleteLinearOrder ℕ∞) :
    I = instCompleteLinearOrderENat ↔
      ∀ x y, I.toLE.le x y ↔ (WithTop.instPreorder (α := ℕ)).toLE.le x y :=
  ⟨fun h => by subst h; exact fun _ _ => Iff.rfl, fun h => completeLinearOrder_ext h⟩

/-- **The supremum on `EReal` is the least upper bound**, for the order `EReal` has before it. -/
@[characterization "the least upper bound"]
theorem eq_ereal_supSet_iff (I : SupSet EReal) :
    I = instSupSetEReal ↔ ∀ s, @IsLUB EReal instPartialOrderEReal.toLE s (I.sSup s) :=
  ⟨fun h => by subst h; exact fun s => instCompleteLinearOrderEReal.isLUB_sSup s,
    fun h => supSet_ext fun s => (h s).unique (instCompleteLinearOrderEReal.isLUB_sSup s)⟩

/-- **The infimum on `EReal` is the greatest lower bound**, for the order `EReal` has before it. -/
@[characterization "the greatest lower bound"]
theorem eq_ereal_infSet_iff (I : InfSet EReal) :
    I = instInfSetEReal ↔ ∀ s, @IsGLB EReal instPartialOrderEReal.toLE s (I.sInf s) :=
  ⟨fun h => by subst h; exact fun s => instCompleteLinearOrderEReal.isGLB_sInf s,
    fun h => infSet_ext fun s => (h s).unique (instCompleteLinearOrderEReal.isGLB_sInf s)⟩

/-! ## `WithTop` and `WithBot` -/

/-- **The lattice structure on `WithTop α` is the only one with its `≤`.** -/
@[characterization "the only lattice structure with the ≤ of WithTop α"]
theorem eq_withTop_lattice_iff {α : Type*} [Lattice α] (I : Lattice (WithTop α)) :
    I = WithTop.lattice ↔ ∀ x y, I.toLE.le x y ↔ (WithTop.instPreorder (α := α)).toLE.le x y :=
  ⟨fun h => by subst h; exact fun _ _ => Iff.rfl, fun h => Lattice.ext h⟩

/-- **The supremum on `WithTop α`**: `⊤` when `⊤` is in the set or the rest of the set is unbounded in
`α`, and otherwise the supremum in `α`. -/
@[characterization "⊤ when ⊤ is in the set or the rest of it is unbounded in α, else the supremum in α"]
theorem eq_withTop_supSet_iff {α : Type*} [LE α] [SupSet α] (I : SupSet (WithTop α)) :
    I = WithTop.instSupSet ↔ ∀ S : Set (WithTop α),
      ((⊤ ∈ S ∨ ¬ BddAbove ((↑) ⁻¹' S : Set α)) → I.sSup S = ⊤) ∧
      (⊤ ∉ S → BddAbove ((↑) ⁻¹' S : Set α) → I.sSup S = ↑(sSup ((↑) ⁻¹' S : Set α))) := by
  constructor
  · rintro rfl S; delta WithTop.instSupSet; dsimp only; grind
  · intro h; refine supSet_ext fun S => ?_
    have := h S; delta WithTop.instSupSet; dsimp only; grind

/-- **The infimum on `WithBot α`**: `⊥` when `⊥` is in the set or the rest of the set is unbounded in
`α`, and otherwise the infimum in `α`. -/
@[characterization "⊥ when ⊥ is in the set or the rest of it is unbounded in α, else the infimum in α"]
theorem eq_withBot_infSet_iff {α : Type*} [LE α] [InfSet α] (I : InfSet (WithBot α)) :
    I = WithBot.instInfSet ↔ ∀ S : Set (WithBot α),
      ((⊥ ∈ S ∨ ¬ BddBelow ((↑) ⁻¹' S : Set α)) → I.sInf S = ⊥) ∧
      (⊥ ∉ S → BddBelow ((↑) ⁻¹' S : Set α) → I.sInf S = ↑(sInf ((↑) ⁻¹' S : Set α))) := by
  constructor
  · rintro rfl S; delta WithBot.instInfSet; dsimp only; grind
  · intro h; refine infSet_ext fun S => ?_
    have := h S; delta WithBot.instInfSet; dsimp only; grind

/-! ## Lifted structures and isomorphisms -/

/-- **The lattice structure lifted along a Galois coinsertion is the only one with the order.** -/
@[characterization "the only lattice structure with the order of β"]
theorem eq_galoisCoinsertion_liftLattice_iff {α β : Type*} {l : α → β} {u : β → α} [P : PartialOrder β]
    [Lattice α] (gi : GaloisCoinsertion u l) (I : Lattice β) :
    I = gi.liftLattice ↔ ∀ x y, I.toLE.le x y ↔ P.toLE.le x y :=
  ⟨fun h => by subst h; exact fun _ _ => Iff.rfl, fun h => Lattice.ext h⟩

/-- **An order isomorphism, as a function, is its underlying equivalence.** -/
@[characterization "the underlying equivalence's function"]
theorem eq_orderIso_funLike_iff (α β : Type*) [LE α] [LE β] (I : FunLike (α ≃o β) α β) :
    I = instFunLikeOrderIso α β ↔ ∀ e : α ≃o β, I.coe e = e.toEquiv.toFun := by
  constructor
  · rintro rfl e; rfl
  · intro h
    obtain ⟨f, hf⟩ := I
    have : f = fun e : α ≃o β => e.toEquiv.toFun := funext h
    subst this; rfl

end MathlibCatalogue
