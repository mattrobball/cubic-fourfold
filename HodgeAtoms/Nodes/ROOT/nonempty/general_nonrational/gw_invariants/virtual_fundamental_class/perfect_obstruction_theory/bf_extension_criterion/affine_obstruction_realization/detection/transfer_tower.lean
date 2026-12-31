module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.transfer_natural.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.transfer_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.transfer_tower.api

public section

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.CategoryTheory.Sheaf (squareCotangentComplexMap resolutionSquareMap)

namespace HodgeAtoms.Stack

universe u
local notation "cc" => ComplexShape.up ℤ

set_option backward.isDefEq.respectTransparency false in
/-- A uniform comparison for all squares over the given topos isomorphism. -/
theorem affineObstruction_transfer_square
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {A B : Sheaf J CommRingCat.{u+1}} (f : A ⟶ B)
    [hd : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))]
    (G : RingedToposMorphism B B) (eG : RingedToposMorphism.Iso G (RingedToposMorphism.id B)) :
  let φ := (ringedInverseImage G.geometric).map f ≫ G.structureMap
  let Q := DerivedCategory.Q (C := SheafOfModules.{u+1} (ringCatSheaf B))
  ∃ a : A ≅ (ringedInverseImage G.geometric).obj A, (f ≫ 𝟙 B = a.hom ≫ φ) ∧
    ∃ c : (ringedToposTotalLeftPullback B B G).obj (Q.obj (cotangentCochainComplexOfSheafMap f)) ≅
      Q.obj (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u+1,u+1,u+1} J f),
      ∀ {D' : Sheaf J CommRingCat.{u+1}} (r' : D' ⟶ B)
        (p : (ringedInverseImage G.geometric).obj A ⟶ D') (hp' : φ = p ≫ r')
        (hap : f ≫ 𝟙 B = (a.hom ≫ p) ≫ r'),
        ∃ v : Q.obj (cotangentCochainComplexOfSheafMap r') ≅
          Q.obj (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u+1,u+1,u+1} J r'),
          ringedToposCotangentMap f r' G p hp' ≫ v.hom =
            c.hom ≫ Q.map (show Stacks.CategoryTheory.Sheaf.cotangentComplex.{u+1,u+1,u+1} J f ⟶
              Stacks.CategoryTheory.Sheaf.cotangentComplex.{u+1,u+1,u+1} J r' from squareCotangentComplexMap
              (resolutionSquareMap.{u+1,u+1,u+1} J (a.hom ≫ p) (𝟙 B) hap)) := by
  intro φ Q
  let _ : (modulePullback B B G).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso B B G).choose
  let _ : (modulePullback B B (RingedToposMorphism.id B)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso B B (RingedToposMorphism.id B)).choose
  let K := cotangentCochainComplexOfSheafMap f
  let j := (NatIso.mapHomologicalComplex (modulePullbackTwoIso eG) cc).app K ≪≫
    (NatIso.mapHomologicalComplex (modulePullbackIdIso B) cc).app K ≪≫
    (Functor.mapHomologicalComplexIdIso _ cc).app K
  obtain ⟨a, ha, he, hb⟩ := affineObstruction_transfer_base f G eG
  obtain ⟨c, hc⟩ := affineObstruction_transfer_derived f G eG
  obtain ⟨u₀, hu⟩ := affineObstruction_transfer_natural f
  refine ⟨a, ha, c ≪≫ Q.mapIso u₀, ?_⟩
  intro D' r' p hp' hap
  let d := j.inv ≫ cotangentTransferComplexMap f r' G p hp'
  obtain ⟨v, hv⟩ := hu r' (a.hom ≫ p) hap d (by
    intro n V x
    have hx := affineObstruction_transfer_generator f r' G eG p hp' n V x
    dsimp only at hx
    rw [he p V, hb V] at hx
    exact hx)
  refine ⟨Q.mapIso v, ?_⟩
  let b : Stacks.CategoryTheory.Sheaf.cotangentComplex.{u+1,u+1,u+1} J f ⟶
      Stacks.CategoryTheory.Sheaf.cotangentComplex.{u+1,u+1,u+1} J r' :=
    squareCotangentComplexMap
    (resolutionSquareMap.{u+1,u+1,u+1} J (a.hom ≫ p) (𝟙 B) hap)
  have h₁ : ringedToposCotangentMap f r' G p hp' = c.hom ≫ Q.map d := hc r' p hp'
  have h₂ : d ≫ v.hom = u₀.hom ≫ b := hv
  rw [h₁]
  change (c.hom ≫ Q.map d) ≫ Q.map v.hom = (c.hom ≫ Q.map u₀.hom) ≫ Q.map b
  rw [Category.assoc, Category.assoc, ← Q.map_comp, ← Q.map_comp, h₂]

set_option backward.isDefEq.respectTransparency false in
/-- Invertibility with the restriction of scalars along the identity removed. -/
theorem affineObstruction_square_invertible
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {A A' B : Sheaf J CommRingCat.{u}} {f : A ⟶ B} {φ : A' ⟶ B}
    (a : A ⟶ A') [IsIso a] (ha : f ≫ 𝟙 B = a ≫ φ) :
    ∃ e : Stacks.CategoryTheory.Sheaf.cotangentComplex.{u,u,u} J f ≅
        Stacks.CategoryTheory.Sheaf.cotangentComplex.{u,u,u} J φ,
      e.hom = squareCotangentComplexMap (resolutionSquareMap.{u,u,u} J a (𝟙 B) ha) := by
  let b := squareCotangentComplexMap (resolutionSquareMap.{u,u,u} J a (𝟙 B) ha)
  exact ⟨asIso b, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The isomorphism on the source complex for the base change can be
chosen before identifying the intermediate ring in the tower. -/
theorem affineObstruction_square_iso
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {A A' B : Sheaf J CommRingCat.{u}} (f : A ⟶ B) (φ : A' ⟶ B)
    (a : A ≅ A') (ha : f ≫ 𝟙 B = a.hom ≫ φ) :
    let L := Stacks.CategoryTheory.Sheaf.cotangentComplex.{u,u,u} J (A := A') (B := B)
    ∃ t : Stacks.CategoryTheory.Sheaf.cotangentComplex.{u,u,u} J f ≅ L φ,
      ∀ {D D' : Sheaf J CommRingCat.{u}} (g : A' ⟶ D) (r : D ⟶ B)
        (hg : g ≫ r = φ) (i : D ≅ D') (r' : D' ⟶ B) (_hi : i.hom ≫ r' = r)
        (p : A' ⟶ D') (_hp : g ≫ i.hom = p) (hap : f ≫ 𝟙 B = (a.hom ≫ p) ≫ r'),
        ∃ t' : Stacks.CategoryTheory.Sheaf.cotangentComplex.{u,u,u} J r' ≅
            Stacks.CategoryTheory.Sheaf.cotangentComplex.{u,u,u} J r,
          (show Stacks.CategoryTheory.Sheaf.cotangentComplex.{u,u,u} J f ⟶
            Stacks.CategoryTheory.Sheaf.cotangentComplex.{u,u,u} J r' from
            squareCotangentComplexMap (resolutionSquareMap.{u,u,u} J (a.hom ≫ p) (𝟙 B) hap)) ≫
            t'.hom = t.hom ≫ eqToHom (congrArg L hg.symm) ≫
              Stacks.CategoryTheory.Sheaf.towerCotangentChangeOfBase.{u,u,u} J g r := by
  intro L
  obtain ⟨t, ht⟩ := affineObstruction_square_invertible a.hom ha
  refine ⟨t, ?_⟩
  intro D D' g r hg i r' hi p hp hap
  have hi' : r' ≫ 𝟙 B = i.inv ≫ r := by
    rw [← hi, Iso.inv_hom_id_assoc, Category.comp_id]
  have hcomm : (a.hom ≫ p) ≫ i.inv = a.hom ≫ g := by
    rw [← hp, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨t', ht'⟩ := affineObstruction_square_invertible i.inv hi'
  refine ⟨t', ?_⟩
  subst φ
  rw [ht, ht', eqToHom_refl, Category.id_comp]
  have hc : f ≫ 𝟙 B = (a.hom ≫ g) ≫ r := ha.trans (Category.assoc _ _ _).symm
  exact (affineObstruction_square_normalized f r' r (a.hom ≫ p) i.inv (a.hom ≫ g)
    hap hi' hc hcomm).trans
    (affineObstruction_square_normalized f (g ≫ r) r a.hom g (a.hom ≫ g) ha
      (Category.comp_id _) hc rfl).symm

set_option backward.isDefEq.respectTransparency false in
/-- Transport the project cotangent map for a change of base along an
endomorphism isomorphic to the identity to the canonical tower map. -/
theorem affineObstruction_transfer_tower
    {C : Type (u+1)} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {A B : Sheaf J CommRingCat.{u+1}} (f : A ⟶ B)
    [hd : HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))]
    (G : RingedToposMorphism B B) (eG : RingedToposMorphism.Iso G (RingedToposMorphism.id B)) :
  let φ := (ringedInverseImage G.geometric).map f ≫ G.structureMap
  let Q := DerivedCategory.Q (C := SheafOfModules.{u+1} (ringCatSheaf B))
  let L := Stacks.CategoryTheory.Sheaf.cotangentComplex.{u+1,u+1,u+1} J (A :=
    (ringedInverseImage G.geometric).obj A) (B := B)
  ∃ c : (ringedToposTotalLeftPullback B B G).obj (Q.obj (cotangentCochainComplexOfSheafMap f)) ≅
      Q.obj (L φ),
    ∀ {D D' : Sheaf J CommRingCat.{u+1}} (g : (ringedInverseImage G.geometric).obj A ⟶ D)
      (r : D ⟶ B) (hg : g ≫ r = φ) (i : D ≅ D') (r' : D' ⟶ B)
      (_hi : i.hom ≫ r' = r) (p : (ringedInverseImage G.geometric).obj A ⟶ D')
      (_hp : g ≫ i.hom = p) (hp' : φ = p ≫ r'),
      ∃ v : Q.obj (cotangentCochainComplexOfSheafMap r') ≅
          Q.obj (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u+1,u+1,u+1} J r),
        ringedToposCotangentMap f r' G p hp' ≫ v.hom =
          c.hom ≫ Q.map (eqToHom (congrArg L hg.symm) ≫
            Stacks.CategoryTheory.Sheaf.towerCotangentChangeOfBase.{u+1,u+1,u+1} J g r) := by
  intro φ Q L
  obtain ⟨a, ha, c, hc⟩ := affineObstruction_transfer_square f G eG
  obtain ⟨t, ht⟩ := affineObstruction_square_iso f φ a ha
  refine ⟨c ≪≫ Q.mapIso t, ?_⟩
  intro D D' g r hg i r' hi p hp hp'
  have hap : f ≫ 𝟙 B = (a.hom ≫ p) ≫ r' := by
    exact ha.trans ((congrArg (fun z => a.hom ≫ z) hp').trans (Category.assoc _ _ _).symm)
  obtain ⟨v, hv⟩ := hc r' p hp' hap
  obtain ⟨t', ht'⟩ := ht g r hg i r' hi p hp hap
  let β := eqToHom (congrArg L hg.symm) ≫
    Stacks.CategoryTheory.Sheaf.towerCotangentChangeOfBase.{u+1,u+1,u+1} J g r
  let b : Stacks.CategoryTheory.Sheaf.cotangentComplex.{u+1,u+1,u+1} J f ⟶
      Stacks.CategoryTheory.Sheaf.cotangentComplex.{u+1,u+1,u+1} J r' :=
    squareCotangentComplexMap
    (resolutionSquareMap.{u+1,u+1,u+1} J (a.hom ≫ p) (𝟙 B) hap)
  have h₁ : b ≫ t'.hom = t.hom ≫ β := ht'
  refine ⟨v ≪≫ Q.mapIso t', ?_⟩
  change ringedToposCotangentMap f r' G p hp' ≫ v.hom ≫ Q.map t'.hom =
    (c.hom ≫ Q.map t.hom) ≫ Q.map β
  have h₂ : ringedToposCotangentMap f r' G p hp' ≫ v.hom = c.hom ≫ Q.map b := hv
  rw [← Category.assoc, h₂, Category.assoc, Category.assoc, ← Q.map_comp, ← Q.map_comp]
  exact congrArg (fun z => c.hom ≫ Q.map z) h₁

end HodgeAtoms.Stack
