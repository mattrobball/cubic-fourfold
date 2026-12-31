module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map_public.toricMap
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.regular_projective_refinement.trivial_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.chart_comparison
import TauCeti.Geometry.Convex.Cone.Basis

/-!
# The toric morphism of the orthant and of a refinement

The toric morphism of a subdivision at a cell where the fan consists of the faces of the orthant is
an isomorphism, and toric morphisms are compatible with refinement.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- The toric morphisms of two subdivisions at a cell are compatible with the morphism of toric
schemes of a refinement. -/
theorem toFanHom_comp_toricMap {K : ConeComplex.{0}} (Δ₁ Δ₂ : K.Subdivision) (c : K.Cell)
    [Fintype (K.rays c)] (h : (Δ₁.fan c).IsSubdivision (Δ₂.fan c)) :
    h.toFanHom.algebraicMap.asOver 𝐒 ≫ Δ₂.toricMap c = Δ₁.toricMap c := by
  have hcomp : (Δ₂.isSubdivision_affineSpace c).toFanHom.comp h.toFanHom =
      (Δ₁.isSubdivision_affineSpace c).toFanHom := by
    rw [← TauCeti.Toric.Fan.IsSubdivision.toFanHom_trans]
  apply Over.OverMorphism.ext
  refine (congrArg (h.toFanHom.algebraicMap ≫ ·) (Δ₂.toricMap_left c)).trans
    (Eq.trans ?_ (Δ₁.toricMap_left c).symm)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact (TauCeti.Toric.FanHom.algebraicMap_comp _ _).symm.trans
    (congrArg (fun k => k.algebraicMap) hcomp)

/-- A pullback along the affine component of a morphism to `Y × T` is a pullback of the product
with `T` along the morphism. -/
theorem exists_isPullback_whiskerRight {X Y T : Over 𝐒} {π : X ⟶ Y} {V P : Scheme.{0}}
    {g : P ⟶ V} {q : P ⟶ X.left} {a : V ⟶ (Y ⊗ T).left}
    (h : IsPullback g q (a ≫ (fst Y T).left) π.left) :
    ∃ Q : P ⟶ (X ⊗ T).left, IsPullback g Q a (π ▷ T).left :=
  ⟨_, (IsPullback.of_right' h.flip ((isPullback_whiskerRight_fst π T).map (Over.forget 𝐒)).flip).flip⟩

/-- A fan whose cones are the faces of the orthant is the fan of affine space. -/
theorem fan_eq_affineSpace_of_cones_eq {K : ConeComplex.{0}} (Γ : K.Subdivision) (c : K.Cell)
    [Fintype (K.rays c)]
    (h : (Γ.fan c).cones = {σ | σ.IsFaceOf (PointedCone.positive ℝ (K.rays c → ℝ))}) :
    Γ.fan c = TauCeti.Toric.Fan.affineSpace (Pi.basisFun ℤ (K.rays c)) (Γ.fan c).lattice := by
  classical
  apply TauCeti.Toric.Fan.ext
  rw [h]
  ext σ
  simp only [Set.mem_ofPred_eq]
  rw [TauCeti.Toric.Fan.mem_affineSpace_cones _ _]
  have hb : (fun j ↦ K.cellLattice c (Pi.basisFun ℤ (K.rays c) j)) = Pi.basisFun ℝ (K.rays c) := by
    funext j k
    by_cases h : j = k <;> simp [ConeComplex.cellLattice, h]
  have hs : PointedCone.hull ℝ (Set.range fun j ↦ K.cellLattice c (Pi.basisFun ℤ (K.rays c) j)) =
      PointedCone.positive ℝ (K.rays c → ℝ) := by
    rw [hb]
    ext v
    rw [Module.Basis.mem_pointedCone_hull_range_iff, PointedCone.mem_positive, Pi.le_def]
    simp
  rw [hs]

/-- The morphism of toric schemes of a subdivision of a fan by an equal fan is an isomorphism. -/
private theorem isIso_algebraicMap_of_eq {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} {Φ Ψ : TauCeti.Toric.Fan i} (e : Φ = Ψ) (h : Φ.IsSubdivision Ψ) :
    IsIso h.toFanHom.algebraicMap := by
  subst e
  have h1 : h.toFanHom.algebraicMap = 𝟙 _ :=
    (congrArg (fun k => k.algebraicMap) (TauCeti.Toric.Fan.IsSubdivision.toFanHom_refl Φ)).trans
      (TauCeti.Toric.FanHom.algebraicMap_id Φ)
  rw [h1]
  infer_instance

/-- If the cones of the fan of `Γ` at `c` are the faces of the orthant, then the toric morphism of
`Γ` at `c` is an isomorphism. -/
theorem isIso_toricMap_of_cones_eq {K : ConeComplex.{0}} (Γ : K.Subdivision) (c : K.Cell)
    [Fintype (K.rays c)]
    (h : (Γ.fan c).cones = {σ | σ.IsFaceOf (PointedCone.positive ℝ (K.rays c → ℝ))}) :
    IsIso (Γ.toricMap c) := by
  have h1 := isIso_algebraicMap_of_eq (fan_eq_affineSpace_of_cones_eq Γ c h)
    (Γ.isSubdivision_affineSpace c)
  have h2 : IsIso (Γ.toricMap c).left := by
    rw [ConeComplex.Subdivision.toricMap_left]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 (Iso.isIso_hom _)
  have h3 : IsIso ((Over.forget 𝐒).map (Γ.toricMap c)) := h2
  exact isIso_of_reflects_iso (Γ.toricMap c) (Over.forget 𝐒)

/-- Every subdivision of the cone complex refines, at each cell, a subdivision by the faces of the
orthants, whose toric morphisms are isomorphisms. -/
theorem exists_orthant_subdivision {K : ConeComplex.{0}} (Δ : K.Subdivision)
    [∀ c, Fintype (K.rays c)] :
    ∃ Γ : K.Subdivision, ∀ c, (Δ.fan c).IsSubdivision (Γ.fan c) ∧ IsIso (Γ.toricMap c) := by
  obtain ⟨Γ, -, -, h⟩ := Δ.exists_trivial_cones
  refine ⟨Γ, fun c => ⟨?_, isIso_toricMap_of_cones_eq Γ c (h c)⟩⟩
  rw [fan_eq_affineSpace_of_cones_eq Γ c (h c)]
  exact Δ.isSubdivision_affineSpace c

end HodgeAtoms
