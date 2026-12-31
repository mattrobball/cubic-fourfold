module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change_helpers
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell

import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_marking.face
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false

set_option quotPrecheck false in
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- The two differential faces give the cotangent roof equation for the
same coefficient comparison as restriction of the target marking. -/
theorem markedTargetDifferentialRoof
    {P Y X V U C : StackInGroupoids.{0}}
    (hP : IsDeligneMumford P) (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    (hV : IsDeligneMumford V) (hU : IsDeligneMumford U) (hC : IsDeligneMumford C)
    (q : St P ⟶ St Y) (p : St P ⟶ St X)
    (k : St V ⟶ St U) (l : St V ⟶ St C)
    (κ : St V ⟶ St P) (ν : St U ⟶ St Y) (i : St C ⟶ St X)
    (cq : k ≫ ν ≅ κ ≫ q) (cp : κ ≫ p ≅ l ≫ i) :
  let J := dmStackDerivedPullback k hU hV
  let N := dmStackDerivedPullback l hC hV
  let L := dmStackDerivedPullback κ hP hV
  let F := dmStackDerivedPullback q hY hP
  let G := dmStackDerivedPullback p hX hP
  let I := dmStackDerivedPullback i hX hC
  ∀ {E : DerivedCategory (DifferentialStackModules Y)}
    {K : DerivedCategory (DifferentialStackModules X)}
    {T : DerivedCategory (DifferentialStackModules P)}
    {A R : DerivedCategory (DifferentialStackModules U)}
    {B S : DerivedCategory (DifferentialStackModules C)}
    {W : DerivedCategory (DifferentialStackModules V)}
    (z : F.obj E ⟶ T) (y : G.obj K ⟶ T) [IsIso z] [IsIso y]
    (ε : A ≅ (dmStackDerivedPullback ν hY hU).obj E) (a : B ≅ I.obj K)
    (d₁ : A ⟶ R) (d₂ : B ⟶ S) (d : L.obj T ⟶ W)
    (c₁ : J.obj R ⟶ W) (c₂ : N.obj S ⟶ W) [IsIso c₁] [IsIso c₂],
  let sq := (dmDerivedPullbackSquareOfTwoCell ν k q κ cq hY hU hP hV).app E
  let sp := (dmDerivedPullbackSquareOfTwoCell p κ i l cp hX hP hC hV).app K
  let sp' := (dmDerivedPullbackSquareOfTwoCell i l p κ cp.symm hX hC hP hV).app K
  let j := asIso z ≪≫ (asIso y).symm
  let α := (J.mapIso ε ≪≫ sq ≪≫ L.mapIso j ≪≫ sp) ≪≫ N.mapIso a.symm
  (J.map ε.hom ≫ sq.hom ≫ L.map z) ≫ d = J.map d₁ ≫ c₁ →
  (N.map a.hom ≫ sp'.hom ≫ L.map y) ≫ d = N.map d₂ ≫ c₂ →
  α.hom ≫ N.map d₂ = J.map d₁ ≫ (asIso c₁ ≪≫ (asIso c₂).symm).hom := by
  intro J N L F G I E K T A R B S W z y hz hy ε a d₁ d₂ d c₁ c₂ hc₁ hc₂ sq sp sp' j α h₁ h₂
  have hs : sp.hom ≫ sp'.hom = 𝟙 _ :=
    dmDerivedPullbackSquareOfTwoCell_hom_symm_app p κ i l cp hX hP hC hV K
  have ha : N.map a.inv ≫ N.map d₂ ≫ c₂ = sp'.hom ≫ L.map y ≫ d := by
    rw [← h₂, Category.assoc, Category.assoc, ← Category.assoc, ← N.map_comp,
      a.inv_hom_id, N.map_id, Category.id_comp]
  apply (cancel_mono c₂).mp
  simp only [α, j, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
    asIso_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [ha, ← Category.assoc sp.hom, hs, Category.id_comp, L.map_comp, Category.assoc,
    ← Category.assoc (L.map (inv y)), ← L.map_comp, IsIso.inv_hom_id, L.map_id, Category.id_comp]
  simpa only [Category.assoc] using h₁

end HodgeAtoms
