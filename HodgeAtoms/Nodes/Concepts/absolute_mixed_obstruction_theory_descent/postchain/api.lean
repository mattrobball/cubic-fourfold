module

public import HodgeAtoms.Nodes.Concepts.is_presented_dm_pullback_iso
import all HodgeAtoms.Nodes.Concepts.is_presented_dm_pullback_iso
import Mathlib.CategoryTheory.MorphismProperty.Basic

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D E : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D] [SmallCategory.{w} E]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology E}
variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
local notation "cochain" => ComplexShape.up ℤ

/-- Replacing the target complex by a chain-isomorphic resolution preserves
a presented comparison between two derived pullbacks. -/
theorem IsPresentedPullbackIso.postcompose (f : RingedToposMorphism R T)
    (g : RingedToposMorphism S T)
    (A : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (B B' : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (j : (ringedToposTotalLeftPullback R T f).obj (DerivedCategory.Q.obj A) ≅
      (ringedToposTotalLeftPullback S T g).obj (DerivedCategory.Q.obj B))
    (hj : IsPresentedPullbackIso f g A B j) (θ : B ≅ B') :
    IsPresentedPullbackIso f g A B'
      (j ≪≫ (ringedToposTotalLeftPullback S T g).mapIso (DerivedCategory.Q.mapIso θ)) := by
  obtain ⟨ha, hb, e, he⟩ := hj
  let G := modulePullback S T g
  let : G.Additive := (modulePullback_preserves_kflat_and_quasi_iso S T g).choose
  let β := ringedToposPullbackCochainComparison S T g
  refine ⟨ha, (β.isIso_app_iff_of_iso θ).mp hb,
    e ≪≫ (G.mapHomologicalComplex cochain).mapIso θ, ?_⟩
  rw [Iso.trans_hom, CategoryTheory.Functor.map_comp, ← Category.assoc, he,
    Category.assoc, Iso.trans_hom, Category.assoc]
  exact congrArg (fun l => j.hom ≫ l) (β.naturality θ.hom).symm

end CategoryTheory.Sheaf
