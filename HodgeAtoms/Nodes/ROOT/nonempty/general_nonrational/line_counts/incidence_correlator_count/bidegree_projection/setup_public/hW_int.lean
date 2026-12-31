module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import Oka.AlgebraicGeometry.ProjectiveSpace.Hyperplane
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.setup_public.W
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod

@[expose] public section


open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

namespace BidegProj

open HodgeAtoms.LineIncidence

open Classical






























scoped instance hW_int (m n : ℕ) : IsIntegral (W m n) := by
  haveI : Smooth (P n).hom := SmoothOfRelativeDimension.smooth n (P n).hom
  haveI : GeometricallyReduced (P n).hom :=
    TauCeti.AlgebraicGeometry.Smooth.geometricallyReduced (P n).hom
  haveI : GeometricallyIrreducible (P n).hom := by
    obtain ⟨y⟩ := (inferInstance : Nonempty (P n).left)
    let j := (P n).left.affineCover.idx y
    let V : Scheme.{0} := (P n).left.affineCover.X j
    let fV : V ⟶ (P n).left := (P n).left.affineCover.f j
    obtain ⟨v, _⟩ := (P n).left.affineCover.covers y
    haveI : Nonempty V := ⟨v⟩
    haveI : PreirreducibleSpace V := ⟨fun s t hs ht hsn htn => by
      obtain ⟨_, ⟨_, ⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩⟩ :=
        (PreirreducibleSpace.isPreirreducible_univ (X := (P n).left)) _ _
          (fV.isOpenEmbedding.isOpenMap s hs) (fV.isOpenEmbedding.isOpenMap t ht)
          (by simpa using hsn.image fV) (by simpa using htn.image fV)
      exact ⟨a, trivial, ha, (fV.isOpenEmbedding.injective hab) ▸ hb⟩⟩
    have : IrreducibleSpace V :=
      { isPreirreducible_univ := PreirreducibleSpace.isPreirreducible_univ
        toNonempty := inferInstance }
    let fU : Spec (.of Γ(V, ⊤)) ⟶ (P n).left := V.isoSpec.inv ≫ fV
    haveI : IrreducibleSpace (PrimeSpectrum Γ(V, ⊤)) :=
      (V.isoSpec.hom.homeomorph).irreducibleSpace_iff.mp inferInstance
    haveI : IsDominant fU :=
      ⟨fU.isOpenEmbedding.isOpen_range.dense ⟨fU (V.isoSpec.hom v), ⟨_, rfl⟩⟩⟩
    haveI : GeometricallyIrreducible (fU ≫ (P n).hom) :=
      TauCeti.AlgebraicGeometry.geometricallyIrreducible_Spec_of_isSepClosed (g := fU ≫ (P n).hom)
    exact TauCeti.AlgebraicGeometry.GeometricallyIrreducible.of_comp_isDominant fU (P n).hom
  have : GeometricallyIntegral (P n).hom :=
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible (P n).hom
  have : Smooth (P m).hom := SmoothOfRelativeDimension.smooth m (P m).hom
  have : LocallyOfFiniteType (P m).hom := inferInstance
  have : IsLocallyNoetherian (P m).left := LocallyOfFiniteType.isLocallyNoetherian (P m).hom
  exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (pullback.fst (P m).hom (P n).hom)

end BidegProj
end
end HodgeAtoms
end
