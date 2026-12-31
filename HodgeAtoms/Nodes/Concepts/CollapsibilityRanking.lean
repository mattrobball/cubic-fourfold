module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- Over an algebraically closed field `K`, a collapsibility ranking on a birational cobordism assigns
an integer to each connected component of the fixed closed-point locus, such that the integer strictly
increases across the relation induced by a nonfixed orbit having limits in the two components, and
such that for every integer `r` the closed points with a limit at `0` in a component of rank above
`r` form a closed set, and so do the closed points with a limit at `∞` in a component of rank
below `r`. -/
@[blueprint "change.697d725e7d62f84df4a4b43b"]
structure collapsibilityRanking
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [IsIntegral X₁] [IsSeparated x₁] [LocallyOfFiniteType x₁] [QuasiCompact x₁]
    [IsIntegral X₂] [IsSeparated x₂] [LocallyOfFiniteType x₂] [QuasiCompact x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂)
    (_B : BirationalCobordism v normal x₁ x₂ φ hφ) : Type where
  /-- The rank of a component of the fixed closed-point locus. -/
  toFun :
    letI := ClosedPointAction.action v
    ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V)) → ℤ
  /-- The rank strictly increases along the relation induced by nonfixed orbits. -/
  map_rel :
    letI := ClosedPointAction.action v
    ∀ {F₁ F₂ : ConnectedComponents (MulAction.fixedPoints Kˣ (closedPoints V))},
      (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.2 F₁ F₂ → toFun F₁ < toFun F₂
  /-- The attracting strata of rank above `r` have a closed union. -/
  isClosed_attracting :
    letI := ClosedPointAction.action v
    ∀ r : ℤ, IsClosed (⋃ F, ⋃ (_ : r < toFun F),
      (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.1 F)
  /-- The repelling strata of rank below `r` have a closed union. -/
  isClosed_repelling :
    letI := ClosedPointAction.action v
    ∀ r : ℤ, IsClosed (⋃ F, ⋃ (_ : toFun F < r),
      (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.2.2.1 F)

end HodgeAtoms
