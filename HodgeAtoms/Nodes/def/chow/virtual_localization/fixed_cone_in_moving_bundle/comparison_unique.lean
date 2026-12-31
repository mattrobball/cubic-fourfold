module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison.api
import TauCeti.CategoryTheory.EssentialImage

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]


/-- The condition on cochain complexes determines the comparison on the
entire derived category, since localization is essentially surjective. -/
theorem isDerivedPullbackHomologyComparison_unique
    (g : Sheaf.RingedToposMorphism R S) (n : ℤ)
    (i₁ i₂ : DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) n ⋙
        Sheaf.modulePullback R S g ≅
      Sheaf.ringedToposTotalLeftPullback R S g ⋙
        DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) n)
    (h₁ : IsDerivedPullbackHomologyComparison g n i₁)
    (h₂ : IsDerivedPullbackHomologyComparison g n i₂) :
    i₁ = i₂ := by
  obtain ⟨hP, hA⟩ := IsDerivedPullbackHomologyComparison.exists g n i₁ h₁
  obtain ⟨_, hB⟩ := IsDerivedPullbackHomologyComparison.exists g n i₂ h₂
  apply Iso.ext
  refine NatTrans.ext_of_essSurj DerivedCategory.Q fun A => ?_
  let F := Sheaf.modulePullback R S g
  have : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S g).choose
  have : F.PreservesHomology := hP
  let H := DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) n
  let B := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj A
  let c := H.map ((Sheaf.ringedToposPullbackCochainComparison R S g).app A) ≫
    (DerivedCategory.homologyFunctorFactors _ n).hom.app B
  have hc : i₁.hom.app (DerivedCategory.Q.obj A) ≫ c =
      F.map ((DerivedCategory.homologyFunctorFactors _ n).hom.app A) ≫
        ((A.sc n).mapHomologyIso F).inv := hA A
  have : IsIso (i₁.hom.app (DerivedCategory.Q.obj A) ≫ c) := by
    rw [hc]
    infer_instance
  have : IsIso c := IsIso.of_isIso_comp_left (i₁.hom.app (DerivedCategory.Q.obj A)) c
  exact (cancel_mono c).mp (hc.trans (hB A).symm)

end HodgeAtoms.Stack
