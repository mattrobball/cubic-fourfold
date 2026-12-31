module

public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

local notation "HCat" => fun (U : TopCat) n =>
  U.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n

/-- Bases of the complex cohomology in each degree are carried along an isomorphism of
varieties to bases in each degree, and the unit to the unit. -/
theorem exists_degreewise_basis_pullback_iso {A B : Over (Spec (CommRingCat.of ℂ))} (e : A ≅ B)
    {ι : ℕ → Type} (b : ∀ q, Module.Basis (ι q) ℂ (HCat (TopCat.of (ComplexPoint A)) q))
    (i₀ : ι 0)
    (hb : b 0 i₀ = TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint A))) :
    ∃ b' : ∀ q, Module.Basis (ι q) ℂ (HCat (TopCat.of (ComplexPoint B)) q),
      b' 0 i₀ = TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint B)) ∧
      ∀ q i, ordinaryCohomologyPullback ℂ (Point.continuousMap e.hom)
        (DirectSum.of (fun q => HCat (TopCat.of (ComplexPoint B)) q) q (b' q i)) =
          DirectSum.of (fun q => HCat (TopCat.of (ComplexPoint A)) q) q (b q i) := by
  classical
  -- The isomorphism induces inverse continuous maps of the spaces of complex points.
  have hAB : (Point.continuousMap e.hom).comp (Point.continuousMap e.inv) =
      ContinuousMap.id (Point ℂ B) := by
    ext z
    show Over.Hom.left ((z ≫ e.inv) ≫ e.hom) = Over.Hom.left z
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  have hBA : (Point.continuousMap e.inv).comp (Point.continuousMap e.hom) =
      ContinuousMap.id (Point ℂ A) := by
    ext z
    show Over.Hom.left ((z ≫ e.hom) ≫ e.inv) = Over.Hom.left z
    rw [Category.assoc, e.hom_inv_id, Category.comp_id]
  have hfg : TopCat.ofHom (Point.continuousMap e.hom) ≫ TopCat.ofHom (Point.continuousMap e.inv) =
      𝟙 _ := by
    rw [← TopCat.ofHom_comp, hBA, TopCat.ofHom_id]
  have hgf : TopCat.ofHom (Point.continuousMap e.inv) ≫ TopCat.ofHom (Point.continuousMap e.hom) =
      𝟙 _ := by
    rw [← TopCat.ofHom_comp, hAB, TopCat.ofHom_id]
  -- In each degree, pullback along the homeomorphism is a linear equivalence.
  let cohEquiv : ∀ q, HCat (TopCat.of (ComplexPoint B)) q ≃ₗ[ℂ]
      HCat (TopCat.of (ComplexPoint A)) q := fun q =>
    LinearEquiv.ofLinearMap
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (Point.continuousMap e.hom)) q).hom
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (Point.continuousMap e.inv)) q).hom
      (by
        rw [← ModuleCat.hom_comp, ← TopCat.singularCohomologyMap_comp, hfg,
          TopCat.singularCohomologyMap_id, ModuleCat.hom_id])
      (by
        rw [← ModuleCat.hom_comp, ← TopCat.singularCohomologyMap_comp, hgf,
          TopCat.singularCohomologyMap_id, ModuleCat.hom_id])
  refine ⟨fun q => (b q).map (cohEquiv q).symm, ?_, ?_⟩
  · -- The unit is carried to the unit.
    show (b 0).map (cohEquiv 0).symm i₀ =
      TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint B))
    have hb' : (b 0).map (cohEquiv 0).symm i₀ = (cohEquiv 0).symm (b 0 i₀) :=
      Module.Basis.map_apply _ _ _
    have key : (cohEquiv 0) (TopCat.singularCohomologyZeroOne (k := ℂ)
          (TopCat.of (ComplexPoint B))) =
        TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint A)) := by
      show (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (Point.continuousMap e.hom)) 0).hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of (ComplexPoint B))) = _
      exact TauCeti.singularCohomologyMap_singularCohomologyZeroOne _
    rw [hb', hb, ← key]
    exact LinearEquiv.symm_apply_apply _ _
  · -- The last clause is pullback along the isomorphism in a single degree.
    intro q i
    show (ordinaryCohomologyPullback ℂ
        (TopCat.ofHom (Point.continuousMap e.hom)).hom).toLinearMap
        (DirectSum.of (fun n => HCat (TopCat.of (ComplexPoint B)) n) q
          ((b q).map (cohEquiv q).symm i)) = _
    have hlin := ordinaryCohomologyPullback_toLinearMap ℂ
      (X := TopCat.of (ComplexPoint A)) (Z := TopCat.of (ComplexPoint B))
      (TopCat.ofHom (Point.continuousMap e.hom))
    rw [hlin, DirectSum.lmap_of, Module.Basis.map_apply]
    congr 1
    show (cohEquiv q) ((cohEquiv q).symm (b q i)) = b q i
    exact LinearEquiv.apply_symm_apply _ _

end HodgeAtoms
