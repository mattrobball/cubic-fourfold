module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Topology.Homotopy.MappingPath.LiftingFunction
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeAtoms.Nodes.Concepts.AnalyticProductCompatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change_private.helpers_0

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Properness of analytification for a projective morphism: for a projective morphism
`p : Y ⟶ S` of schemes over `Spec ℂ`, the induced map on complex points
`Y(ℂ) ⟶ S(ℂ)` is a proper map of topological spaces. No smoothness is used. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.family_invariance.ehresmann_fibration.proper"]
theorem ehresmannFibration_isProperMap {Y S : Over (Spec ↧ℂ)} (p : Y ⟶ S)
    [IsProjective p.left] :
    IsProperMap ⇑(Point.continuousMap p) := by
  obtain ⟨P⟩ :=
    (inferInstance : IsProjective p.left).nonempty_presentation
  -- The relative projective space, as a scheme over `Spec ℂ`.
  let T : Over (Spec ↧ℂ) :=
    Over.mk (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) S.left ≫ S.hom)
  let i : Y ⟶ T := Over.homMk P.immersion (by
    show P.immersion ≫ (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) S.left ≫ S.hom) =
      Y.hom
    rw [← CategoryTheory.Category.assoc, P.immersion_toBase]
    exact Over.w p)
  let q : T ⟶ S := Over.homMk (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) S.left) rfl
  have hpq : i ≫ q = p := by
    apply Over.OverMorphism.ext
    exact P.immersion_toBase
  have hi : Topology.IsClosedEmbedding (Point.map i) := by
    have : IsClosedImmersion i.left := P.isClosedImmersion
    exact ComplexPoint.isClosedEmbedding_map_of_closedImmersion i
  -- Absolute projective space over `Spec ℂ`.
  let Pabs : Over (Spec ↧ℂ) :=
    Over.mk (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec ↧ℂ))
  -- The fibre product `Pabs ×_{Spec ℂ} S`.
  let Z : Over (Spec ↧ℂ) :=
    Over.mk (Limits.pullback.fst Pabs.hom S.hom ≫ Pabs.hom)
  -- The second projection `Z ⟶ S`.
  let p₂ : Z ⟶ S := Over.homMk (Limits.pullback.snd Pabs.hom S.hom)
    Limits.pullback.condition.symm
  have hprod_snd : ∀ z : ComplexPoint Z,
      (analyticProductCompatibility Pabs S z).2 = Point.map p₂ z := by
    intro z
    rfl
  -- The base-change identification `Z ≅ T` in `Over (Spec ℂ)`.
  let eIso := projectiveSpaceBaseChangeIso P.ambientDimension S.hom
  have hinv_snd : eIso.inv ≫
        Limits.pullback.snd (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec ↧ℂ))
          S.hom =
      ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) S.left := by
    rw [← projectiveSpaceBaseChangeIso_hom_over, ← CategoryTheory.Category.assoc,
      Iso.inv_hom_id, CategoryTheory.Category.id_comp]
  let E : Z ≅ T :=
    { hom := Over.homMk eIso.hom (by
        show eIso.hom ≫ (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) S.left ≫ S.hom) =
          Limits.pullback.fst Pabs.hom S.hom ≫ Pabs.hom
        rw [← CategoryTheory.Category.assoc, projectiveSpaceBaseChangeIso_hom_over]
        exact Limits.pullback.condition.symm)
      inv := Over.homMk eIso.inv (by
        show eIso.inv ≫ (Limits.pullback.fst Pabs.hom S.hom ≫ Pabs.hom) =
          ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) S.left ≫ S.hom
        rw [show Limits.pullback.fst Pabs.hom S.hom ≫ Pabs.hom =
            Limits.pullback.snd Pabs.hom S.hom ≫ S.hom from Limits.pullback.condition,
          ← CategoryTheory.Category.assoc]
        exact congrArg (· ≫ S.hom) hinv_snd)
      hom_inv_id := by
        apply Over.OverMorphism.ext
        exact Iso.hom_inv_id eIso
      inv_hom_id := by
        apply Over.OverMorphism.ext
        exact Iso.inv_hom_id eIso }
  have hEq : E.inv ≫ p₂ = q := by
    apply Over.OverMorphism.ext
    exact hinv_snd
  have hcomp : Point.map q =
      Prod.snd ∘ (analyticProductCompatibility Pabs S) ∘ Point.map E.inv := by
    funext z
    rw [Function.comp_apply, Function.comp_apply, hprod_snd, ← Point.map_comp_apply, hEq]
  have hcompact : CompactSpace (ComplexPoint Pabs) :=
    AlgebraicGeometry.ComplexProjectiveSpace.instCompactSpaceProjectiveSpaceComplexPoint
      P.ambientDimension
  have hinv_proper : IsProperMap (Point.map E.inv) := by
    have h := (Point.isoMapHomeomorph E).symm.isProperMap
    convert h using 1
    funext z
    rfl
  have hq : IsProperMap (Point.map q) := by
    rw [hcomp]
    exact isProperMap_snd_of_compactSpace.comp
      ((analyticProductCompatibility Pabs S).isProperMap.comp hinv_proper)
  have hmap : Point.map p = Point.map q ∘ Point.map i := by
    funext z
    rw [Function.comp_apply, ← Point.map_comp_apply, hpq]
  rw [show ⇑(Point.continuousMap p) = Point.map p from rfl, hmap]
  exact hq.comp hi.isProperMap

end HodgeAtoms
