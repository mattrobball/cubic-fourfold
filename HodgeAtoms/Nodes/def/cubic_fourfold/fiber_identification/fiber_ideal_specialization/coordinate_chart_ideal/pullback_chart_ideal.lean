module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_ideal_specialization.coordinate_chart_ideal.pullback_chart_ideal.le_principal
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_ideal_specialization.coordinate_chart_ideal.pullback_chart_ideal.principal_le
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universal_hypersurface
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

/-- On a chart containing the point, the pulled-back universal ideal is principal. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_ideal_specialization.coordinate_chart_ideal.pullback_chart_ideal"]
theorem cubicFiber_pullback_chart_ideal
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (b : Spec (CommRingCat.of ℂ) ⟶
      «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (hb : HodgeAtoms.IsCubicFormPoint F hhom b)
    (k : { d : Fin 6 →₀ ℕ // d.degree = 3 }) (hk : F.coeff k.1 ≠ 0) (i : Fin 6) :
    (let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
     let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
       (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
     let U := «def.parameter_space_of_cubics.universal_hypersurface»
     let iU : U.left ⟶ pullback PV.hom P5.hom := by
       unfold U «def.parameter_space_of_cubics.universal_hypersurface»
       exact Scheme.IdealSheafData.subschemeι _
     let g : P5.left ⟶ pullback PV.hom P5.hom :=
       ((⟨b, hb.1⟩ : SplitEpi PV.hom).pullback P5.hom).section_
     let W : P5.left.affineOpens := ⟨Proj.basicOpen
       (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i),
       Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X _ _) Nat.one_pos⟩
     let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
       MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
     letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
     let hx : MvPolynomial.X (R := ℂ) (σ := Fin 6) i ∈ ℬ 1 :=
       MvPolynomial.isHomogeneous_X _ _
     ((iU.ker).comap g).ideal W =
       (Ideal.span
         {Away.mk ℬ hx 3 F hhom}).map
         (Proj.basicOpenIsoAway ℬ (MvPolynomial.X i) hx Nat.one_pos).hom.hom) := by
  dsimp only
  have h1 := cubicFiber_pullback_chart_ideal_le_principal F hF hhom b hb k hk i
  have h2 := cubicFiber_pullback_chart_ideal_principal_le F hF hhom b hb k hk i
  dsimp only at h1 h2
  exact le_antisymm h1 h2

end
