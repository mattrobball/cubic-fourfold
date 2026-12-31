module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.fiber_etale.finite_flat_case.neighborhood_of_etale_fiber.stalk_maximal_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber.fiber_regularity.fiber_etale.finite_flat_case.neighborhood_of_etale_fiber.residue_separable

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Étaleness of the residue-field fiber of a finite flat morphism of finite presentation gives étale neighborhoods at
all points of that fiber. -/
@[blueprint "finite_flat_case_etale_neighborhood_from_fiber"]
theorem finite_flat_case_etale_neighborhood_from_fiber
    (A B : Over (Spec (CommRingCat.of ℂ)))
    (g : A ⟶ B)
    (y : ComplexPoint B)
    (V : B.left.Opens) (hyV : y.underlying ∈ V)
    (hfinite : IsFinite (g.left ∣_ V)) (hflat : Flat (g.left ∣_ V))
    (hlfp : LocallyOfFinitePresentation (g.left ∣_ V))
    (hfiber : Etale ((g.left ∣_ V).fiberToSpecResidueField ⟨y.underlying, hyV⟩))
    (x : ComplexPoint A) (hx : Point.map g x = y) :
    ∃ U : A.left.Opens, x.underlying ∈ U ∧ Etale (U.ι ≫ g.left) := by
  set f := g.left ∣_ V with hf_def
  have hxV : x.underlying ∈ g.left ⁻¹ᵁ V := by
    change g.left x.underlying ∈ V
    rw [← Point.underlying_map, hx]
    exact hyV
  let x' : ↥(g.left ⁻¹ᵁ V).toScheme := ⟨x.underlying, hxV⟩
  have hfx' : f x' = ⟨y.underlying, hyV⟩ := by
    apply Subtype.ext
    rw [hf_def, morphismRestrict_base_coe]
    change g.left x.underlying = y.underlying
    rw [← Point.underlying_map, hx]
  have hunr : (f.stalkMap x').hom.FormallyUnramified := by
    have hfib : FormallyUnramified (f.fiberToSpecResidueField (f x')) := by
      rw [hfx']; infer_instance
    have hA := stalkMap_map_maximalIdeal_of_formallyUnramified_fiber f x' hfib
    letI := (f.stalkMap x').hom.toAlgebra
    have := Scheme.Hom.isLocalHom_stalkMap_toAlgebra f x'
    have hB := isSeparable_residueField_of_formallyUnramified_fiber f x' hfib
    haveI : Algebra.IsSeparable (IsLocalRing.ResidueField _) (IsLocalRing.ResidueField _) := hB
    have := Scheme.Hom.essFiniteType_stalkMap_toAlgebra f x'
    exact Algebra.FormallyUnramified.of_map_maximalIdeal hA
  obtain ⟨U', hxU', hU'⟩ :=
    (Scheme.Hom.etaleAt_iff_stalkMap f x').mpr ⟨Flat.stalkMap f x', hunr⟩
  refine ⟨(U'.ι ≫ (g.left ⁻¹ᵁ V).ι).opensRange, ⟨⟨x', hxU'⟩, rfl⟩, ?_⟩
  let e := IsOpenImmersion.isoOfRangeEq (U'.ι ≫ (g.left ⁻¹ᵁ V).ι)
    (U'.ι ≫ (g.left ⁻¹ᵁ V).ι).opensRange.ι (by simp)
  have hfac : (U'.ι ≫ (g.left ⁻¹ᵁ V).ι).opensRange.ι ≫ g.left =
      e.inv ≫ (U'.ι ≫ f) ≫ V.ι := by
    have h1 : e.inv ≫ U'.ι ≫ (g.left ⁻¹ᵁ V).ι = (U'.ι ≫ (g.left ⁻¹ᵁ V).ι).opensRange.ι :=
      IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
    rw [← h1]
    simp only [Category.assoc, hf_def, morphismRestrict_ι]
  rw [hfac]
  infer_instance

end HodgeAtoms
