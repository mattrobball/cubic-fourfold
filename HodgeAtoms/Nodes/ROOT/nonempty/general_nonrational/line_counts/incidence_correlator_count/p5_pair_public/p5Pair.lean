module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Topology.ContinuousMap.Ordered

/-! The fixed data shared by the incidence correlator count: `ℙ⁵_ℂ × ℙ⁵_ℂ`, its off-diagonal open
`(ℙ⁵ × ℙ⁵) ∖ Δ`, the comparison with the product of standard projective spaces, the two pulled-back
`𝒪(1)` line bundles on the off-diagonal, and the coefficients of `F(x + t y)`. -/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.LineIncidence

/-- Projective space `ℙ⁵` over `Spec ℂ`. -/
abbrev P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))

/-- The structure morphism `ℙ⁵ ⟶ Spec ℂ`. -/
abbrev P5.toBase : P5 ⟶ Spec (CommRingCat.of ℂ) :=
  ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))

/-- The product `ℙ⁵_ℂ ×_ℂ ℙ⁵_ℂ`, as the fibre product of the two structure morphisms. -/
@[blueprint "incidence_correlator_count_p5_pair"]
abbrev p5Pair : Scheme.{0} := pullback P5.toBase P5.toBase

/-- The structure morphism of `ℙ⁵ × ℙ⁵` to `Spec ℂ` (through the first factor). -/
instance p5Pair_over : p5Pair.Over (Spec (CommRingCat.of ℂ)) :=
  ⟨pullback.fst P5.toBase P5.toBase ≫ P5.toBase⟩

/-- `ℙ⁵ × ℙ⁵` is locally of finite type over `ℂ`. -/
instance p5Pair_locallyOfFiniteType : LocallyOfFiniteType (p5Pair ↘ Spec (CommRingCat.of ℂ)) := by
  change LocallyOfFiniteType (pullback.fst P5.toBase P5.toBase ≫ P5.toBase); infer_instance

/-- `ℙ⁵ × ℙ⁵` is locally Noetherian. -/
instance p5Pair_isLocallyNoetherian : IsLocallyNoetherian p5Pair :=
  LocallyOfFiniteType.isLocallyNoetherian (p5Pair ↘ Spec (CommRingCat.of ℂ))

/-- The diagonal `ℙ⁵ ⟶ ℙ⁵ × ℙ⁵`. -/
abbrev p5Diagonal : P5 ⟶ p5Pair := pullback.diagonal P5.toBase

/-- The off-diagonal open subset `(ℙ⁵ × ℙ⁵) ∖ Δ`: the complement of the (closed) image of the
diagonal. -/
@[blueprint "incidence_correlator_count_p5_off_diagonal"]
abbrev p5OffDiagonal : p5Pair.Opens :=
  ⟨(Set.range p5Diagonal)ᶜ, isOpen_compl_iff.mpr p5Diagonal.isClosedEmbedding.isClosed_range⟩

/-- The off-diagonal open `(ℙ⁵ × ℙ⁵) ∖ Δ` as a scheme. -/
abbrev p5Inc : Scheme.{0} := p5OffDiagonal.toScheme

/-- The structure morphism of `(ℙ⁵ × ℙ⁵) ∖ Δ` to `Spec ℂ`. -/
abbrev p5Inc.toBase : p5Inc ⟶ Spec (CommRingCat.of ℂ) :=
  p5OffDiagonal.ι ≫ pullback.fst P5.toBase P5.toBase ≫ P5.toBase

/-- `(ℙ⁵ × ℙ⁵) ∖ Δ` is a scheme over `Spec ℂ`. -/
instance p5Inc_over : p5Inc.Over (Spec (CommRingCat.of ℂ)) := ⟨p5Inc.toBase⟩

/-- The inclusion of `(ℙ⁵ × ℙ⁵) ∖ Δ` is a morphism over `Spec ℂ`. -/
instance p5OffDiagonal_ι_isOver : p5OffDiagonal.ι.IsOver (Spec (CommRingCat.of ℂ)) := ⟨rfl⟩

/-- `(ℙ⁵ × ℙ⁵) ∖ Δ` is locally of finite type over `ℂ`. -/
instance p5Inc_locallyOfFiniteType : LocallyOfFiniteType (p5Inc ↘ Spec (CommRingCat.of ℂ)) := by
  change LocallyOfFiniteType p5Inc.toBase; infer_instance

/-- `(ℙ⁵ × ℙ⁵) ∖ Δ` is locally Noetherian. -/
instance p5Inc_isLocallyNoetherian : IsLocallyNoetherian p5Inc :=
  LocallyOfFiniteType.isLocallyNoetherian (p5Inc ↘ Spec (CommRingCat.of ℂ))











end HodgeAtoms.LineIncidence

end
