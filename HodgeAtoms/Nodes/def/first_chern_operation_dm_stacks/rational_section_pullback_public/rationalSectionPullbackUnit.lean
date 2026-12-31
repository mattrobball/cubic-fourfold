module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

section construction

variable {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))




/-- The map from the inverse image `f⁻¹|L|` of the underlying sheaf of sets of `L` to the
underlying presheaf of sets of `f^*L`: the unit `M ⟶ E_α(M)` of extension of scalars along the
structure map, for `M` the module inverse image of `L`. -/
def rationalSectionPullbackUnit :
    ((inducedEtaleRingedToposMorphism φ hY hX).geometric.L.obj
      ((sheafCompose (etaleTopology Y.toSchPseudofunctor) (CategoryTheory.forget AddCommGrpCat.{u + 1})).obj
        ((SheafOfModules.toSheaf _).obj
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj L)))).obj ⟶
      (rationalSectionPullbackTarget φ hX hY L).val.presheaf ⋙
        CategoryTheory.forget AddCommGrpCat.{u + 1} := by
  let ρ := inducedEtaleRingedToposMorphism φ hY hX
  let K := etaleTopology X.toSchPseudofunctor
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{u + 1})).map ρ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} K).inv.app
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))
  letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  letI := (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
    (F := 𝟭 _) (J := K) (K := K) α).isRightAdjoint
  let M := (Sheaf.moduleInverseImage ρ.geometric (structureSheafCommRing Y.toSchPseudofunctor)).obj
    ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj L)
  let η := (SheafOfModules.pullbackPushforwardAdjunction.{u + 1} α).unit.app M
  exact Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map η.val)
    (CategoryTheory.forget AddCommGrpCat.{u + 1})





end construction

end HodgeAtoms.Stack
