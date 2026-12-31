module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_row
import HodgeAtoms.Nodes.Concepts.cotangent_tower_row.api

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- The tower row is short exact: in each simplicial degree the second resolved algebra
is polynomial over the first, so the map of extended differentials is injective. -/
@[blueprint "cotangent_tower_row_short_exact"]
theorem cotangentTowerRow_shortExact {E : Type u} [SmallCategory E] {J : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A P R : Sheaf J CommRingCat.{u}} (a : A ⟶ P) (b : P ⟶ R) :
    (cotangentTowerRow a b).ShortExact := by
  have hmono : Mono ((towerCochainFunctor R).map (towerDifferentialsMap a.hom b.hom)) :=
    towerCochainFunctor_map_mono _ fun n => by
      refine ⟨fun {Z} g₁ g₂ h => ?_⟩
      apply PresheafOfModules.hom_ext
      intro U
      have hU := towerDifferentialsMap_app_mono a.hom b.hom U n
      exact (cancel_mono _).mp (congrArg (fun t => t.app U) h)
  have := hmono
  exact cotangentTowerRow_shortExact_of_mono a b

end HodgeAtoms.Stack
