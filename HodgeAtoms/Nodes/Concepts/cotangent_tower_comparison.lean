module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_row
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap

public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- `r` compares the third term of the tower row with the standard cotangent complex of
`b : P ⟶ R`: it is induced by a simplicial map `ψ` from the second resolved algebras to the
standard resolution of `R` over `P`, compatible with the augmentations to `R` and sending the
first resolved algebras to `P` through their augmentation. -/
@[blueprint "cotangent_tower_comparison"]
def IsCotangentTowerComparison {E : Type u} [SmallCategory E] {J : GrothendieckTopology E}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A P R : Sheaf J CommRingCat.{u}} (a : A ⟶ P) (b : P ⟶ R)
    (r : (cotangentTowerRow a b).X₃ ⟶ cotangentCochainComplexOfSheafMap b) : Prop :=
  let Y := towerStages a.hom b.hom
  let Z := presheafCotangentAugmentedStages b.hom
  ∃ (ψ : ∀ n, (Y.obj n).left.right.right ⟶ (Z.obj n).left.right)
    (w : Y ⋙ towerRightAug a.hom b.hom ⋙
        PresheafCotangent.augmentedDifferentials (a.hom ≫ b.hom) ⟶
      presheafCotangentSimplicialModule b.hom),
    (∀ {n m} (θ : n ⟶ m), (Y.map θ).left.right.right ≫ ψ m = ψ n ≫ (Z.map θ).left.right) ∧
    (∀ n, ψ n ≫ (Z.obj n).hom.right = (Y.obj n).hom.right.right) ∧
    (∀ n, (Y.obj n).left.hom.right ≫ ψ n = (Y.obj n).hom.left.right ≫ (Z.obj n).left.hom) ∧
    (∀ n U x, (w.app n).app U
        (PresheafCotangent.generator ((towerRightAug a.hom b.hom).obj (Y.obj n)) U x) =
      PresheafCotangent.generator (Z.obj n) U ((ψ n).app U x)) ∧
    (cotangentTowerRow a b).g ≫ r = (towerCochainFunctor R).map w

end HodgeAtoms.Stack
