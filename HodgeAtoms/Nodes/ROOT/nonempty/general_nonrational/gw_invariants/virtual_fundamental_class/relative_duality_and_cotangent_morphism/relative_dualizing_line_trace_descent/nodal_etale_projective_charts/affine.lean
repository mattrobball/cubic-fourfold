module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_etale_projective_charts.site
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityRamification.ResolutionSpreadOutProjective
import Mathlib.AlgebraicGeometry.Cover.Open

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms

universe u

/-- An étale neighbourhood on which a family of curves is H-projective can be shrunk
around a chosen point to an affine étale neighbourhood, by restricting to an affine open
chart of the neighbourhood through that point. -/
theorem nodalEtaleAffine {S C U : Scheme.{u}} (f : C ⟶ S) (a : U ⟶ S) [Etale a] (u : U)
    (hproj : Stacks.AlgebraicGeometry.IsProjectiveMorphism (Limits.pullback.snd f a)) :
    ∃ (R : CommRingCat.{u}) (a' : Spec R ⟶ S) (v : Spec R), Etale a' ∧ a' v = a u ∧
      Stacks.AlgebraicGeometry.IsProjectiveMorphism (Limits.pullback.snd f a') := by
  let 𝒰 := U.affineOpenCover
  obtain ⟨v, hv⟩ := 𝒰.covers u
  have houter := (IsPullback.of_hasPullback (Limits.pullback.snd f a) (𝒰.f (𝒰.idx u))).paste_horiz
    (IsPullback.of_hasPullback f a)
  have hsnd := IsPullback.isoPullback_hom_snd houter
  have he : houter.isoPullback.inv ≫
        Limits.pullback.snd (Limits.pullback.snd f a) (𝒰.f (𝒰.idx u)) =
      Limits.pullback.snd f (𝒰.f (𝒰.idx u) ≫ a) := by
    have h2 := congrArg (fun t => houter.isoPullback.inv ≫ t) hsnd
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h2
    exact h2.symm
  refine ⟨𝒰.X (𝒰.idx u), 𝒰.f (𝒰.idx u) ≫ a, v, inferInstance, ?_, ?_⟩
  · rw [AlgebraicGeometry.Scheme.Hom.comp_apply, hv]
  · rw [← he]
    exact Stacks.AlgebraicGeometry.IsProjectiveMorphism.iso_comp houter.isoPullback.symm
      (hproj.baseChange (𝒰.f (𝒰.idx u)))

end HodgeAtoms
