module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_local_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.trivial_quotient_atlas.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Cones

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Pulling the tautological section back along a scaled point gives
the scalar multiple of its pullback along the original point. -/
theorem chartSectionRestriction_smul {S W : Scheme.{0}} (p : W ⟶ S)
    (F : FiniteLocallyFreeSheaf W)
    (hD : SheafOfModules.IsCoherent
      ((FiniteLocallyFreeSheaf.toQuasicoherent W).obj F.dual).obj) :
    let D := (FiniteLocallyFreeSheaf.toQuasicoherent W).obj F.dual
    let A := (dualPicardChartSymmetricCone D hD).representedStackAction p
    let t := Over.mk (gradedConeProj (dualPicardChartSymmetricConeAlgebra D hD))
    let i := dualPicardChartConeSchemeIsoTotalSpace F hD
    ∀ (s : Γ((Scheme.Modules.pullback t.hom).obj F.obj, ⊤)),
      (totalSpaceSectionPoint F t s).left = i.hom →
    ∀ (T : Over W) (r : Γ(T.left, ⊤)) (x y : T ⟶ t),
      ((A.m T.left r).obj ⟨⟨x.left⟩⟩).down.as = y.left →
      F.obj.bigPresheaf.presheaf.map y.op s = r • (show Γ((Scheme.Modules.pullback T.hom).obj F.obj, ⊤) from F.obj.bigPresheaf.presheaf.map x.op s) := by
  intro D A t i s hs T r x y hy
  have hx : x.left ≫ i.hom =
      (totalSpaceSectionPoint F T (F.obj.bigPresheaf.presheaf.map x.op s)).left := by
    rw [totalSpaceSectionPoint_restrict F x s, Over.comp_left, hs]
  have h := chartConeSection_smul p F hD T r (F.obj.bigPresheaf.presheaf.map x.op s) x.left hx
  have he : totalSpaceSectionPoint F T (F.obj.bigPresheaf.presheaf.map y.op s) =
      totalSpaceSectionPoint F T (r • (show Γ((Scheme.Modules.pullback T.hom).obj F.obj, ⊤) from F.obj.bigPresheaf.presheaf.map x.op s)) := by
    apply Over.OverMorphism.ext
    rw [totalSpaceSectionPoint_restrict F y s, Over.comp_left, hs, ← hy]
    exact h
  rw [totalSpaceSectionPoint_def, totalSpaceSectionPoint_def] at he
  exact ((Scheme.Modules.pullback T.hom).obj F.obj).unitHomEquivTop.symm.injective
    ((totalSpaceHomEquiv F T).symm.injective he)

end HodgeAtoms
