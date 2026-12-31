module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.mate_class.api
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.mate_class.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.projected_section.api
import all HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.projected_section.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.cycle_apply.api
public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace HodgeAtoms.Stack

universe u

variable {C D C' D' : Type (u+1)}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
  {R' : Sheaf J' CommRingCat.{u+1}} {S' : Sheaf K' CommRingCat.{u+1}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasSheafify J' AddCommGrpCat.{u+1}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasSheafify K' AddCommGrpCat.{u+1}] [K'.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))

variable
  [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R))]
  [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf R'))]
  [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S))]
  [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S'))]

open HomologicalComplex CategoryTheory.Limits
/-- Signed transport compares the actual degree-one maps of any two
presentations of the intrinsic projections. -/
theorem markedProjectedTransport
    [(modulePullback R S f).Additive] [(modulePullback R' S' f').Additive]
    [(modulePullback S S' g).Additive]
    {N : SheafOfModules.{u+1} (ringCatSheaf S)} {N' : SheafOfModules.{u+1} (ringCatSheaf S')}
    (t : (modulePullback S S' g).obj N ≅ N')
    {Y : DerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S))}
    {Y' : DerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf S'))}
    (b : (ringedToposTotalLeftPullback S S' g).obj Y ≅ Y')
    (z : Y ⟶ (DerivedCategory.singleFunctor _ (-1)).obj N)
    (z' : Y' ⟶ (DerivedCategory.singleFunctor _ (-1)).obj N')
    (hs : MarkedSignedCycles f f' g t b.hom z z')
    (G : SheafOfModules.{u+1} (ringCatSheaf S) ⥤ SheafOfModules.{u+1} (ringCatSheaf S'))
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (i : modulePullback S S' g ≅ G) :
    let L := ringedToposTotalLeftPullback S S' g
    let F := modulePullback S S' g
    let A := SheafOfModules.{u+1} (ringCatSheaf S)
    let B := SheafOfModules.{u+1} (ringCatSheaf S')
    let c := ringedToposPullbackCochainComparison S S' g
    ∀ (a : L ≅ G.mapDerivedCategory),
      (∀ X : CochainComplex A ℤ, a.hom.app (DerivedCategory.Q.obj X) = c.app X ≫ DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex i.hom (ComplexShape.up ℤ)).app X) ≫
          G.mapDerivedCategoryFactors.inv.app X) →
    letI := derived_monoidal_structure S
    letI := derived_monoidal_structure S'
    letI := (derivedSheafMonoidalClosed S).some
    letI := (derivedSheafMonoidalClosed S').some
    letI : F.Monoidal := modulePullbackMonoidal S S' g
    letI : L.Monoidal := (pullback_symmetric_monoidal S S' g).toMonoidal
    let H := DerivedCategory.homologyFunctor A 1
    let H' := DerivedCategory.homologyFunctor B 1
    let m := monoidalInternalDualComparison F N ≫ (pre t.inv).app (𝟙_ B)
    ∀ (u : SheafOfModules.dual N ⟶ H.obj ((ihom Y).obj (𝟙_ _)))
      (v : SheafOfModules.dual N' ⟶ H'.obj ((ihom Y').obj (𝟙_ _))),
    MarkedProjectedSection f z u → MarkedProjectedSection f' z' v →
    G.map u ≫ (G.mapDerivedCategoryCompHomologyFunctorIso 1).inv.app ((ihom Y).obj (𝟙_ _)) ≫
      H'.map (a.inv.app ((ihom Y).obj (𝟙_ _)) ≫ monoidalInternalDualComparison L Y ≫
        (pre b.inv).app (𝟙_ _)) =
    (i.inv.app (SheafOfModules.dual N) ≫ m) ≫ v := by
  intro L F A B c a ha H H' m u v hu hv
  unfold MarkedProjectedSection at hu hv
  obtain ⟨P,d,hp,Ξ,y,hy,h₁⟩ := hu
  obtain ⟨P',d',hp',Ξ',y',hy',h₂⟩ := hv
  unfold MarkedSignedCycles at hs
  have hc := hs Ξ Ξ' hp hp' G i y y' hy hy' a (ha _)
  with_reducible_and_instances
    exact markedCycleTransportApply S S' g G i m _ _ _ _ Ξ.dualIso.symm Ξ'.dualIso.symm
      _ _ _ _ b a y y' hc u v h₁ h₂

end HodgeAtoms.Stack
