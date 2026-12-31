module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "chartTop " T:max => (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
  (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object).v
  (((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object).isEtale).obj ⊤

set_option quotPrecheck false in
local notation "restrictL " Y:max L:max =>
  ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj L :
    SheafOfModules (ringCatSheaf (structureSheafCommRing (Y).toSchPseudofunctor)))

set_option quotPrecheck false in
local notation "ptAt " U:max j:max => projectiveBundlePoint (etaleElemToCoGroth U j)

set_option quotPrecheck false in
local notation "hTAt " U:max j:max => schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base

set_option backward.isDefEq.respectTransparency false in
/-- Section pullback at the point of an initial element `j` of a chart `U`, evaluated at a
section pair whose arrow restricts `s` to the same section as the chart isomorphism restricts
`t`, is the ordinary étale pullback comparison applied to the initial sections equivalence of
`t`, for any comparison `C` whose adjoint evaluates by restriction. -/
theorem initialSectionsEquivOf_bridge {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u+1} (structureSheaf Y.toSchPseudofunctor))
    {U V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (j : U.V.obj.Elements)
    (i : IsInitial j)
    (C : letI := (etalePostcomp_isContinuous hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
        (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i))
      Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (projectiveBundlePoint (etaleElemToCoGroth U j)) hY
          (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)) ≅
        SheafOfModules.pushforward.{u + 1}
          (F := etalePostcompFunctor (projectiveBundlePoint (etaleElemToCoGroth U j))
            (initialPoint_etale U j i))
          (etalePostcompRingCatIso hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
            (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i)).hom)
    (hC : ∀ (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
      (V' : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (W' : AlgebraicSpaceEtaleObject (schemeStack (etaleElemToCoGroth U j).base).toSchPseudofunctor)
      (p : (sectionPairPresheaf (projectiveBundlePoint (etaleElemToCoGroth U j)) V' hY
        (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)).obj (op W'))
      (s : M.val.obj (op V')),
      (C.hom.app M).val.app (op W') (etaleSectionPullback (projectiveBundlePoint (etaleElemToCoGroth U j))
        hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base) M V' W' p s) =
      M.val.map (etalePostcompSectionPairToHom hY
        (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
        (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i) p).op s)
    (p : (sectionPairPresheaf (ptAt U j) V hY (hTAt U j)).obj
      (op (chartTop (etaleElemToCoGroth U j).base)))
    (s : L.val.obj (op V)) (t : L.val.obj (op U))
    (ht : (restrictL Y L).val.map (etalePostcompSectionPairToHom hY (hTAt U j) (ptAt U j)
        (initialPoint_etale U j i) p).op s =
      (restrictL Y L).val.map (initialChartIso U j i).hom.op t) :
    etaleSectionPullback (ptAt U j) hY (hTAt U j) (restrictL Y L) V
        (chartTop (etaleElemToCoGroth U j).base) p s =
      (projectiveBundleTestEtalePullbackIso hY L (ptAt U j)).hom.val.app
        (op (chartTop (etaleElemToCoGroth U j).base)) (initialSectionsEquivOf hY L U j i C t) := by
  have h1 := hC (restrictL Y L) V (chartTop (etaleElemToCoGroth U j).base) p s
  have h2 := initialSectionsEquivOf_compIso hY L U j i C t
  exact natIso_app_val_injective C (restrictL Y L) (op (chartTop (etaleElemToCoGroth U j).base))
    (h1.trans (ht.trans h2.symm))

end HodgeAtoms.Stack
