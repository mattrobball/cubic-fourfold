module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation:max "P5" => ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))

/-- The fibre over a field point of a map to `P^5` that factors through a cartesian square is
again a line with twisting sheaf `O(1)`. -/
theorem lineFibre_of_cartesian {T C D : Scheme.{0}} {K : Type} [Field K]
    (π : C ⟶ T) (t : Spec (.of K) ⟶ T) (f : C ⟶ P5)
    (q : D ⟶ C) (d : D ⟶ Spec (.of K)) (hp : IsPullback q d π t)
    (g : D ⟶ P5) (hg : q ≫ f = g)
    (e : D ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K))
    (he : e.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) = d)
    (htw : Nonempty ((Scheme.Modules.pullback
      (e.inv ≫ g ≫ (standardProjectiveComparison 5).inv)).obj
      (standardProjectiveO1 5).2.obj ≅
      Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1)) :
    ∃ e : pullback π t ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K),
      e.hom ≫ Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 2) K) =
        pullback.snd π t ∧
      Nonempty
        ((Scheme.Modules.pullback
            (e.inv ≫ pullback.fst π t ≫ f ≫
              (standardProjectiveComparison 5).inv)).obj
          (standardProjectiveO1 5).2.obj ≅
          Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin 2) K) 1) := by
  refine ⟨hp.isoPullback.symm ≪≫ e, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, he]
    exact hp.isoPullback_inv_snd
  · rw [Iso.trans_inv, Iso.symm_inv, Category.assoc, ← Category.assoc hp.isoPullback.hom,
      hp.isoPullback_hom_fst, ← Category.assoc q, hg]
    exact htw

end HodgeAtoms
