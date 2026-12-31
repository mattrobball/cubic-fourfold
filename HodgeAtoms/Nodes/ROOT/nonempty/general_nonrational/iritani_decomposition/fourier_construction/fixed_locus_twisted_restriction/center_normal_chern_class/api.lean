module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.center_normal_chern_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.center_normal_chern_class
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.chern
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial TauCeti.AlgebraicGeometry
open scoped BigOperators Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)

/-- The analytic normal Chern classes of a smooth centre `Z ⊂ X` coincide with the algebraic
Chern classes of any rank-`r` bundle on `Z` isomorphic to the dual of its conormal sheaf. -/
theorem centerNormalChernClass_eq_algebraicBundleChernClass
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (N : FiniteLocallyFreeSheaf.FixedRank Z[X.over,I].left r)
    (e : N.1.obj ≅ SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj)
    (a : TopologicalVectorBundleOnPointsAtlas Z[X.over,I] r N.1.obj) :
    centerNormalChernClass X I r hcodim =
      fun i : Fin (r + 1) =>
        algebraicBundleChernClass Z[X.over,I] r N ℂ
          (i.cast (congrArg (· + 1)
            (Module.finrank_fin_fun (R := ℂ) (n := r)).symm)) := by
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : IsProjective X.over.hom := X.projective
  funext i
  unfold centerNormalChernClass
  exact congrFun (masterNormalChernClass_normalSpace_eq_algebraic X.over I r hr hcodim N e a ℂ)
    (i.cast (congrArg (· + 1) (Module.finrank_fin_fun (R := ℂ) (n := r)).symm))

end HodgeAtoms
