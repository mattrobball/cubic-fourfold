module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_iso
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The section map of the explicit canonical section-presheaf isomorphism is postcomposition
with the canonical isomorphism of test projective bundles. -/
theorem projectiveBundleNativePullbackSections_isoData_app_val
    {S : Scheme.{u}} (X Y : StackOver S)
    (hX : IsDeligneMumford X.X) (hY : IsDeligneMumford Y.X)
    (p : StackOver.Hom Y X) (F : StackFiniteLocallyFreeModule X.X) {r : ℕ}
    (hF : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck)
    (s : (stackProjectiveBundleSections hY
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F))
      (stackFiniteLocallyFree_toEtale_hasRank hY _ r
        (fun y t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj y) t))).obj (op x)) :
    ((projectiveBundleNativePullbackSections_isoData X Y hX hY p F hF).hom.app (op x) s).1 =
      s.1 ≫ (projectiveBundleTestPullbackPoint p.left hY hX
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F))
        (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY _ r
          (fun y t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj y) t))
        (stackFiniteLocallyFree_toEtale_hasRank hX F r hF) x
        ((stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY
            (stackFiniteLocallyFree_pullback p.left F)
            (fun y t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj y) t) x) ≪≫
          (stackProjectiveBundle_testModuleIsoPullbackCompatible X hX F hF
            ((Pseudofunctor.CoGrothendieck.map p.left).obj x)).symm)).val.hom := by
  rfl

end HodgeAtoms.Stack