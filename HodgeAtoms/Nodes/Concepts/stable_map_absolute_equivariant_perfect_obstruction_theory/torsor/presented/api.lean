module

public import HodgeAtoms.Nodes.Concepts.is_presented_dm_pullback_iso
import all HodgeAtoms.Nodes.Concepts.is_presented_dm_pullback_iso
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.double_to_map_complex_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma.two_term_pullback
public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

open CategoryTheory.Sheaf
namespace HodgeAtoms

variable {C D E : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D] [SmallCategory.{w} E]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
local notation "cochain" => ComplexShape.up ℤ

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- An isomorphism between pulled-back differentials gives a presented
derived identification, with its specified cochain comparison. -/
theorem twoTermPresentedPullback (f : RingedToposMorphism R T) (g : RingedToposMorphism S T)
    (d : Arrow (SheafOfModules.{w} (ringCatSheaf R)))
    (d' : Arrow (SheafOfModules.{w} (ringCatSheaf S)))
    (hl : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) d.left)
    (hr : SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) d.right)
    (hl' : SheafOfModules.isFiniteLocallyFree (ringCatSheaf S) d'.left)
    (hr' : SheafOfModules.isFiniteLocallyFree (ringCatSheaf S) d'.right) :
    let F := modulePullback R T f
    let G := modulePullback S T g
    letI : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R T f).choose
    letI : G.Additive := (modulePullback_preserves_kflat_and_quasi_iso S T g).choose
    let A := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf R)) (-1)).obj d
    let B := (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf S)) (-1)).obj d'
    let step : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
    let distinct : (-1 : ℤ) ≠ 0 := by decide
    letI := doubleToMapComplexIsIso F d.hom step distinct
    letI := doubleToMapComplexIsIso G d'.hom step distinct
    let iF := asIso (HomologicalComplex.doubleToMapHomologicalComplex F d.hom step distinct)
    let iG := asIso (HomologicalComplex.doubleToMapHomologicalComplex G d'.hom step distinct)
    let a := (ringedToposPullbackCochainComparison R T f).app A
    let b := (ringedToposPullbackCochainComparison S T g).app B
    ∀ e : F.mapArrow.obj d ≅ G.mapArrow.obj d',
    let k := iF.symm ≪≫
      (cochainDoubleFunctor (SheafOfModules.{w} (ringCatSheaf T)) (-1)).mapIso e ≪≫ iG
    ∃ j : (ringedToposTotalLeftPullback R T f).obj (DerivedCategory.Q.obj A) ≅
        (ringedToposTotalLeftPullback S T g).obj (DerivedCategory.Q.obj B),
      IsPresentedPullbackIso f g A B j ∧ a ≫ DerivedCategory.Q.map k.hom = j.hom ≫ b := by
  intro F G A B step distinct iF iG a b e k
  have ha : IsIso a := isIso_pullbackCochainComparison_twoTerm_of_finiteLocallyFree f (-1) d hl hr
  have hb : IsIso b := isIso_pullbackCochainComparison_twoTerm_of_finiteLocallyFree g (-1) d' hl' hr'
  let j := asIso a ≪≫ DerivedCategory.Q.mapIso k ≪≫ (asIso b).symm
  have h : a ≫ DerivedCategory.Q.map k.hom = j.hom ≫ b := by
    simp [j, Category.assoc]
  exact ⟨j, ⟨ha, hb, k, h⟩, h⟩

end HodgeAtoms
