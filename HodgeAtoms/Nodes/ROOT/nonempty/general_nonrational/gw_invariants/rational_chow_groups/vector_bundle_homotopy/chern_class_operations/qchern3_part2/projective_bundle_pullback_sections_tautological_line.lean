module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_package
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_line_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_line_compat_core
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_dm

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Canonical-form case of projective-bundle base change: the projective bundles and
tautological twists are the actual canonical stacks at the original and pulled-back modules. -/
private theorem projectiveBundlePullbackSections_tautologicalLine_canonical
    {S : Scheme.{u}} {Y Y' : StackOver S}
    (hY : IsDeligneMumford Y.X) (hY' : IsDeligneMumford Y'.X)
    (g : StackOver.Hom Y' Y) (F : StackFiniteLocallyFreeModule Y.X) {r : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r) :
    ∃ gp : StackOver.Hom (stackProjectiveBundleStack Y' hY'
        (stackFiniteLocallyFree_toEtale (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F))
        (stackFiniteLocallyFree_toEtale_hasRank hY' (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F) r
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)))
      (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F r hF)),
      IsTwoCartesian gp.left (stackProjectiveBundleProj Y' hY'
        (stackFiniteLocallyFree_toEtale (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F))
        (stackFiniteLocallyFree_toEtale_hasRank hY' (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F) r
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))).left
        (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F r hF)).left g.left ∧
      Nonempty (rationalSectionPullbackTarget
      (X := (stackProjectiveBundleStack Y' hY' (stackFiniteLocallyFree_toEtale (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F)) (stackFiniteLocallyFree_toEtale_hasRank hY' (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F) r (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))).X)
      (Y := (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F r hF)).X)
      gp.left (stackProjectiveBundle_isDeligneMumford hY'
        (stackFiniteLocallyFree_toEtale (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F))
        (stackFiniteLocallyFree_toEtale_hasRank hY' (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F) r
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)))
        (stackProjectiveBundle_isDeligneMumford hY (stackFiniteLocallyFree_toEtale F)
          (stackFiniteLocallyFree_toEtale_hasRank hY F r hF))
        (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y hY F hF).twisting) ≅
        stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y' hY'
          (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F)
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)).twisting) := by
  obtain ⟨gp, hCart, hproj, hsec⟩ :=
    projectiveBundlePullback_sectionsPackage hY hY' g F hF
      (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF)
      (stackProjectiveBundle_testModuleIsoPullbackCompatible Y' hY'
        (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F)
        (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))
      (fun a => stackProjectiveBundle_testModuleIsoPullbackCompatible_trans Y hY F hF a)
      (fun a => stackProjectiveBundle_testModuleIsoPullbackCompatible_trans Y' hY'
        (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F)
        (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t) a)
  simp only [StackOver.toOver_left] at hsec
  have hfun : (@Pseudofunctor.CoGrothendieck.map Scheme _ ((stackProjectiveBundleStack Y' hY' (stackFiniteLocallyFree_toEtale (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F)) (stackFiniteLocallyFree_toEtale_hasRank hY' (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F) r (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))).X.toSchPseudofunctor) ((stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F r hF)).X.toSchPseudofunctor) gp.left) ⋙
        Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY
          (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F r hF)).left =
      Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y' hY'
          (stackFiniteLocallyFree_toEtale (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F))
          (stackFiniteLocallyFree_toEtale_hasRank hY' (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F) r
            (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))).left ⋙
        (@Pseudofunctor.CoGrothendieck.map Scheme _ (Y'.X.toSchPseudofunctor) (Y.X.toSchPseudofunctor) g.left)
:= by
    exact (Pseudofunctor.CoGrothendieck.map_comp_eq gp.left
      (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F r hF)).left).symm.trans
      ((congrArg Pseudofunctor.CoGrothendieck.map hproj).trans
        (Pseudofunctor.CoGrothendieck.map_comp_eq
          (stackProjectiveBundleProj Y' hY'
            (stackFiniteLocallyFree_toEtale (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F))
            (stackFiniteLocallyFree_toEtale_hasRank hY' (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F) r
              (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))).left g.left))
  obtain ⟨φiso, hφtrans⟩ :=
    projectiveBundlePullback_lineIso_compatible Y Y' hY hY' g.left F
      (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F r hF)
      (stackFiniteLocallyFree_toEtale (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F))
      (stackFiniteLocallyFree_toEtale_hasRank hY' (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F) r
        (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))
      gp.left
      (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF)
      (stackProjectiveBundle_testModuleIsoPullbackCompatible Y' hY'
        (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F)
        (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))
      (fun a => stackProjectiveBundle_testModuleIsoPullbackCompatible_trans Y hY F hF a)
      (fun a => stackProjectiveBundle_testModuleIsoPullbackCompatible_trans Y' hY'
        (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F)
        (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t) a)
      hfun hsec
  refine ⟨gp, hCart, ?_⟩
  rw [(stackTautologicalLineSubbundle Y hY F hF).twisting_eq,
    (stackTautologicalLineSubbundle Y' hY' (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F)
      (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)).twisting_eq]
  exact tautologicalLineModule_dual_pullback_toEtale_iso Y Y' hY hY'
    (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F r hF)
    (stackFiniteLocallyFree_toEtale (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F))
    (stackFiniteLocallyFree_toEtale_hasRank hY' (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F) r
      (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))
    gp.left (stackProjectiveBundle_isDeligneMumford hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F r hF))
      (stackProjectiveBundle_isDeligneMumford hY'
        (stackFiniteLocallyFree_toEtale (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F))
        (stackFiniteLocallyFree_toEtale_hasRank hY' (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F) r
          (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)))
      φiso hφtrans

/-- Transport of the canonical base-change result to arbitrary identified projective
bundles, projections and twisting modules, by substitution along the identifications. -/
private theorem projectiveBundlePullbackSections_tautologicalLine_transport
    {S : Scheme.{u}} {Y Y' : StackOver S}
    (hY : IsDeligneMumford Y.X) (hY' : IsDeligneMumford Y'.X)
    (g : StackOver.Hom Y' Y) (F : StackFiniteLocallyFreeModule Y.X) {r : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (P' : StackOver S) (p' : StackOver.Hom P' Y')
    (L' : SheafOfModules.{u + 1} (structureSheaf P'.X.toSchPseudofunctor))
    (hP' : IsDeligneMumford P'.X)
    (P : StackOver S) (p : StackOver.Hom P Y)
    (L : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
    (hP : IsDeligneMumford P.X)
    (hP'eq : P' = stackProjectiveBundleStack Y' hY'
      (stackFiniteLocallyFree_toEtale (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F))
      (stackFiniteLocallyFree_toEtale_hasRank hY' (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F) r
        (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)))
    (hPeq : P = stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F r hF))
    (hp' : HEq p' (stackProjectiveBundleProj Y' hY'
      (stackFiniteLocallyFree_toEtale (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F))
      (stackFiniteLocallyFree_toEtale_hasRank hY' (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F) r
        (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t))))
    (hp : HEq p (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F r hF)))
    (hL' : HEq L' (stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y' hY'
      (@stackFiniteLocallyFree_pullback Y'.X Y.X g.left F)
      (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)).twisting))
    (hL : HEq L (stackFiniteLocallyFree_toEtale
      (stackTautologicalLineSubbundle Y hY F hF).twisting)) :
    ∃ gp : StackOver.Hom P' P, IsTwoCartesian gp.left p'.left p.left g.left ∧
      Nonempty (rationalSectionPullbackTarget (X := P'.X) (Y := P.X) gp.left hP' hP L ≅ L') := by
  subst hP'eq
  subst hPeq
  have hp'' : p' = stackProjectiveBundleProj Y' hY'
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g.left F))
      (stackFiniteLocallyFree_toEtale_hasRank hY' (stackFiniteLocallyFree_pullback g.left F) r
        (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)) :=
    eq_of_heq hp'
  subst hp''
  have hp'' : p = stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F r hF) :=
    eq_of_heq hp
  subst hp''
  have hL'' : L' = stackFiniteLocallyFree_toEtale (stackTautologicalLineSubbundle Y' hY'
      (stackFiniteLocallyFree_pullback g.left F)
      (fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t)).twisting :=
    eq_of_heq hL'
  subst hL''
  have hL'' : L = stackFiniteLocallyFree_toEtale
      (stackTautologicalLineSubbundle Y hY F hF).twisting :=
    eq_of_heq hL
  subst hL''
  exact projectiveBundlePullbackSections_tautologicalLine_canonical hY hY' g F hF

/-- Projective-bundle base change is 2-Cartesian and carries the étale tautological twist. -/
@[blueprint "projective_bundle_pullback_sections_tautological_line"]
theorem projectiveBundlePullbackSections_tautologicalLine
    {S : Scheme.{u}} {Y Y' : StackOver S}
    (hY : IsDeligneMumford Y.X) (hY' : IsDeligneMumford Y'.X)
    (g : StackOver.Hom Y' Y) (F : StackFiniteLocallyFreeModule Y.X) {r : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (P P' : StackOver S) (p : StackOver.Hom P Y) (p' : StackOver.Hom P' Y')
    (hP : IsDeligneMumford P.X) (hP' : IsDeligneMumford P'.X)
    (L : SheafOfModules.{u + 1} (structureSheaf P.X.toSchPseudofunctor))
    (L' : SheafOfModules.{u + 1} (structureSheaf P'.X.toSchPseudofunctor))
    (hCanonical :
      let F_et := stackFiniteLocallyFree_toEtale F
      let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY F r hF
      let gF := stackFiniteLocallyFree_pullback g.left F
      let hgr : ∀ (x : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
          (gF.pullback x).rank t = r :=
        fun x t => hF ((Pseudofunctor.CoGrothendieck.map g.left).obj x) t
      let gF_et := stackFiniteLocallyFree_toEtale gF
      let hgF_et := stackFiniteLocallyFree_toEtale_hasRank hY' gF r hgr
      P = stackProjectiveBundleStack Y hY F_et hF_et ∧
        P' = stackProjectiveBundleStack Y' hY' gF_et hgF_et ∧
        HEq p (stackProjectiveBundleProj Y hY F_et hF_et) ∧
        HEq p' (stackProjectiveBundleProj Y' hY' gF_et hgF_et) ∧
        HEq L (stackFiniteLocallyFree_toEtale
          (stackTautologicalLineSubbundle Y hY F hF).twisting) ∧
        HEq L' (stackFiniteLocallyFree_toEtale
          (stackTautologicalLineSubbundle Y' hY' gF hgr).twisting)) :
    ∃ gp : StackOver.Hom P' P,
      IsTwoCartesian gp.left p'.left p.left g.left ∧
      Nonempty (rationalSectionPullbackTarget gp.left hP' hP L ≅ L') := by
  obtain ⟨hPeq, hP'eq, hpEq, hp'Eq, hLEq, hL'Eq⟩ := hCanonical
  exact projectiveBundlePullbackSections_tautologicalLine_transport hY hY' g F hF
    P' p' L' hP' P p L hP hP'eq hPeq hp'Eq hpEq hL'Eq hLEq

end HodgeAtoms.Stack
