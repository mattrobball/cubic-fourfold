module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleSections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_test_pullback_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_iso.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Explicit natural isomorphism between the section presheaves of `P(p^* F)` and `P(F)`,
built from the canonical chosen test-module comparison isomorphisms
`stackProjectiveBundle_testModuleIsoPullbackCompatible`. This is
`projectiveBundleNativePullbackSections_isoData`. -/
def nativePullbackSectionsIso
    {S : Scheme.{u}} (X Y : StackOver S)
    (hX : IsDeligneMumford X.X) (hY : IsDeligneMumford Y.X)
    (p : StackOver.Hom Y X) (F : StackFiniteLocallyFreeModule X.X) {r : ℕ}
    (hF : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r) :
    let G := stackFiniteLocallyFree_pullback p.left F
    let hG_rank : ∀ (y : Y.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
        (G.pullback y).rank t = r :=
      fun y t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj y) t
    let F_et := stackFiniteLocallyFree_toEtale F
    let G_et := stackFiniteLocallyFree_toEtale G
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hX F r hF
    let hG_et := stackFiniteLocallyFree_toEtale_hasRank hY G r hG_rank
    let m := Pseudofunctor.CoGrothendieck.map p.left
    stackProjectiveBundleSections hY G_et hG_et ≅
      m.op ⋙ stackProjectiveBundleSections hX F_et hF_et :=
  projectiveBundleNativePullbackSections_isoData X Y hX hY p F hF

/-- On each section `s` over a test point `y`, `nativePullbackSectionsIso` postcomposes `s`
with the scheme projective-bundle isomorphism induced by the canonical comparison `ψ y ≪≫ (φ (m y))⁻¹`. -/
theorem nativePullbackSectionsIso_hom_app_val
    {S : Scheme.{u}} (X Y : StackOver S)
    (hX : IsDeligneMumford X.X) (hY : IsDeligneMumford Y.X)
    (p : StackOver.Hom Y X) (F : StackFiniteLocallyFreeModule X.X) {r : ℕ}
    (hF : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (y : Y.X.toSchPseudofunctor.CoGrothendieck)
    (s : (stackProjectiveBundleSections hY
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p.left F))
      (stackFiniteLocallyFree_toEtale_hasRank hY (stackFiniteLocallyFree_pullback p.left F) r
        (fun z t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj z) t))).obj (op y)) :
    let G := stackFiniteLocallyFree_pullback p.left F
    let hG_rank : ∀ (z : Y.X.toSchPseudofunctor.CoGrothendieck) (t : z.base),
        (G.pullback z).rank t = r :=
      fun z t => hF ((Pseudofunctor.CoGrothendieck.map p.left).obj z) t
    let F_et := stackFiniteLocallyFree_toEtale F
    let G_et := stackFiniteLocallyFree_toEtale G
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hX F r hF
    let hG_et := stackFiniteLocallyFree_toEtale_hasRank hY G r hG_rank
    let m := Pseudofunctor.CoGrothendieck.map p.left
    let φ := stackProjectiveBundle_testModuleIsoPullbackCompatible X hX F hF
    let ψ := stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY G hG_rank
    ((nativePullbackSectionsIso X Y hX hY p F hF).hom.app (op y) s).val =
      s.val ≫ (projectiveBundleTestPullbackPoint p.left hY hX G_et F_et hG_et hF_et y
        (ψ y ≪≫ (φ (m.obj y)).symm)).val.hom := by
  intro G hG_rank F_et G_et hF_et hG_et m φ ψ
  exact projectiveBundleNativePullbackSections_isoData_app_val X Y hX hY p F hF y s

end HodgeAtoms.Stack
