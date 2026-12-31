module

public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.projection_quotient_iso
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.trivial_cells
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.atlas_natural.api
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false

variable {k : Type} [Field k]
local notation "G" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Act" X:max => trivialCoherentAction (yonedaGrp.obj G) (X).val

/-- The pullback along a trivial quotient projection commutes, up to carrier isomorphism,
with pullback by an equivariant map to a separated DM stack. -/
theorem trivialActionQuotientProjection_pullback_natural
    (F L : FppfSliceStack (Spec (CommRingCat.of k)))
    (hD : IsDeligneMumford (OnBase L).X) (hS : dmFiniteTypeProperStacks.IsSeparatedStack (OnBase L))
    (f : (Act F).action ⟶ (Act L).action)
    {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) F F (Act F) (𝟙 _) d)
    {u : _} (hu : IsTorsorQuotientCoconeEvaluation (𝟙 G) L L (Act L) (𝟙 _) u)
    (B : StackFiniteLocallyFreeModule (OnBase L).X) :
    Nonempty ((stackFiniteLocallyFree_pullback (stackActionQuotientMap G F L (Act F) (Act L) f).left
      (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection G L u hu).left B)).carrier ≅
      (stackFiniteLocallyFree_pullback (trivialActionQuotientProjection G F d hd).left
        (stackFiniteLocallyFree_pullback (coherentActionUnderlyingMap G F (Act F) L (Act L) f).left
          B)).carrier) := by
  let t := (stackActionQuotientAtlasMap G F (Act F)).left
  let s := (stackActionQuotientAtlasMap G L (Act L)).left
  let j := (stackActionQuotientMap G F L (Act F) (Act L) f).left
  let a := (trivialActionQuotientProjection G L u hu).left
  let p := (trivialActionQuotientProjection G F d hd).left
  let b := (coherentActionUnderlyingMap G F (Act F) L (Act L) f).left
  refine exists_projection_pullback_iso_of_trivial_action F
    (splitTorusOverSpecIso k (ULift.{0} (Fin 1))) (OnBase L) hD hS
    (Y := (stackActionQuotient G L (Act L)).X) (Y' := (OnBase F).X) j a p b ?_ B
  have glue {X Y U V : SchPseudofunctor.{0}} (t : X ⟶ U) (s : Y ⟶ V)
      (j : U ⟶ V) (a : V ⟶ Y) (p : U ⟶ X) (b : X ⟶ Y)
      (nat : t ≫ j ≅ b ≫ s) (α : t ≫ p ≅ 𝟙 X) (β : s ≫ a ≅ 𝟙 Y) :
      Nonempty (t ≫ (j ≫ a) ≅ t ≫ (p ≫ b)) :=
    ⟨(Bicategory.associator t j a).symm ≪≫ Bicategory.whiskerRightIso nat a ≪≫
      Bicategory.associator b s a ≪≫ Bicategory.whiskerLeftIso b β ≪≫
      Bicategory.rightUnitor b ≪≫ (Bicategory.leftUnitor b).symm ≪≫
      Bicategory.whiskerRightIso α.symm b ≪≫ Bicategory.associator t p b⟩
  exact (glue (X := (OnBase F).X.toSchPseudofunctor) (Y := (OnBase L).X.toSchPseudofunctor)
    (U := (stackActionQuotient G F (Act F)).X.toSchPseudofunctor)
    (V := (stackActionQuotient G L (Act L)).X.toSchPseudofunctor) t s j a p b
    (stackActionQuotientAtlasMap_natural G F L (Act F) (Act L) f).some
    (atlas_trivialActionQuotientProjection_iso G F hd).some
    (atlas_trivialActionQuotientProjection_iso G L hu).some).some

end HodgeAtoms
