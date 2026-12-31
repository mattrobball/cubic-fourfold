module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.blowup_pullback_injective.left_inverse.fundamental_class_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.blowup_pullback_injective.left_inverse.blowup_fundamental_class_data
public import Hironaka.Scheme.BlowUp.UniversalProperty
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.GDelta.MetrizableSpace

public section

open CategoryTheory

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.blowup_pullback_injective.left_inverse"]
theorem blowup_pullback_left_inverse
    {B X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))}
    (φ : B ⟶ X)
    (I : X.left.IdealSheafData)
    (hXsmooth : AlgebraicGeometry.Smooth X.hom)
    (hXconnected : _root_.IsConnected (Set.univ : Set X.left))
    (hXprojective : AlgebraicGeometry.IsProjective X.hom)
    (hZsmooth : AlgebraicGeometry.Smooth (I.subschemeι ≫ X.hom))
    (hZconnected : _root_.IsConnected (Set.univ : Set I.subscheme))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : topologicalKrullDim X.left = topologicalKrullDim I.subscheme + r)
    (hblowup : AlgebraicGeometry.IsBlowUp I φ.left)
    (n : ℕ) :
    ∃ g : ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n).obj
        (Opposite.op (TopCat.of (AlgebraicGeometry.ComplexPoint B)))) ⟶
      ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n).obj
        (Opposite.op (TopCat.of (AlgebraicGeometry.ComplexPoint X)))),
      g.hom.comp
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n).map
          (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap φ)).op).hom) =
        LinearMap.id := by
  obtain ⟨d, hBT2, hXT2, hBChart, hXChart, hBCompact, hXCompact, hdata⟩ :=
    HodgeAtoms.blowup_fundamental_class_data φ I hXsmooth hXconnected hXprojective
      hZsmooth hZconnected r hr hcodim hblowup
  letI := hBT2
  letI := hXT2
  letI := hBChart
  letI := hXChart
  letI := hBCompact
  letI := hXCompact
  obtain ⟨oB, oX, hfund⟩ := hdata
  exact HodgeAtoms.fundamental_class_transfer d n (AlgebraicGeometry.ComplexPoint B)
    (AlgebraicGeometry.ComplexPoint X) oB oX
    (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap φ)) hfund

@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.blowup_pullback_injective"]
theorem blowup_pullback_injective
    {B X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ))}
    (φ : B ⟶ X)
    (I : X.left.IdealSheafData)
    (hXsmooth : AlgebraicGeometry.Smooth X.hom)
    (hXconnected : _root_.IsConnected (Set.univ : Set X.left))
    (hXprojective : AlgebraicGeometry.IsProjective X.hom)
    (hZsmooth : AlgebraicGeometry.Smooth (I.subschemeι ≫ X.hom))
    (hZconnected : _root_.IsConnected (Set.univ : Set I.subscheme))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : topologicalKrullDim X.left = topologicalKrullDim I.subscheme + r)
    (hblowup : AlgebraicGeometry.IsBlowUp I φ.left)
    (k : ℤ) :
    match k with
    | .ofNat n =>
        Function.Injective (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n).map
          (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap φ)).op).hom)
    | .negSucc _ => True := by
  cases k with
  | ofNat n =>
      obtain ⟨g, hleft⟩ := blowup_pullback_left_inverse φ I hXsmooth
        hXconnected hXprojective hZsmooth hZconnected r hr hcodim hblowup n
      have hleft_apply : ∀ z, g.hom
          (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n).map
            (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap φ)).op).hom z) = z := by
        intro z
        simpa only [LinearMap.comp_apply, LinearMap.id_apply] using
          LinearMap.congr_fun hleft z
      intro x y hxy
      calc
        x = g.hom (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n).map
            (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap φ)).op).hom x) :=
          (hleft_apply x).symm
        _ = g.hom (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n).map
            (TopCat.ofHom (AlgebraicGeometry.Point.continuousMap φ)).op).hom y) := by rw [hxy]
        _ = y := hleft_apply y
  | negSucc _ => trivial

end HodgeAtoms
