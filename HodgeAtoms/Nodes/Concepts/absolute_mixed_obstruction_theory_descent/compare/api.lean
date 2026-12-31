module

public import HodgeAtoms.Nodes.Concepts.is_presented_dm_pullback_iso
import all HodgeAtoms.Nodes.Concepts.is_presented_dm_pullback_iso
public import HodgeAtoms.Nodes.Concepts.is_presented_cochain_pullback_iso.api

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


/-- A chain comparison between pullbacks followed by a presented identification
with a third complex still comes from a chain isomorphism. -/
theorem IsPresentedPullbackIso.comp_cochain (f : RingedToposMorphism R T) (g : RingedToposMorphism S T)
    (A : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (B : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (j : (ringedToposTotalLeftPullback R T f).obj (DerivedCategory.Q.obj A) ≅
      (ringedToposTotalLeftPullback S T g).obj (DerivedCategory.Q.obj B))
    (hj : IsPresentedPullbackIso f g A B j)
    (L : CochainComplex (SheafOfModules.{w} (ringCatSheaf T)) ℤ)
    (k : (ringedToposTotalLeftPullback S T g).obj (DerivedCategory.Q.obj B) ≅
      DerivedCategory.Q.obj L)
    (hk : IsPresentedCochainPullbackIso g B L k) :
    IsPresentedCochainPullbackIso f A L (j ≪≫ k) := by
  obtain ⟨_, _, e, he⟩ := hj
  obtain ⟨l, hl⟩ := (isPresentedCochainPullbackIso_iff ..).mp hk
  refine (isPresentedCochainPullbackIso_iff ..).mpr ⟨e ≪≫ l, ?_⟩
  rw [Iso.trans_hom, Functor.map_comp, ← Category.assoc, he, Category.assoc, hl, Iso.trans_hom]

end CategoryTheory.Sheaf
