module
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_image.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_differential
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_row_short_exact
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.relation_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.prism_correction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.augmented_lifts
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.middle_resolution.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_prism
public section
open CategoryTheory Opposite CochainComplex CochainComplex.mappingCone
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open PresheafCotangent
universe w
variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A P R : Sheaf J CommRingCat.{w}} (a : A ⟶ P) (b : P ⟶ R)

/-- A lifted relation in the middle tower has differential equal to the
image of the corresponding generators in any left resolution. -/
theorem towerBoundary_change :
    let Y := towerStages a.hom b.hom
    let Z := Y ⋙ towerLeftAug a.hom b.hom
    let U := Y ⋙ towerRightAug a.hom b.hom
    let F := augmentedDifferentials (a.hom ≫ b.hom)
    let n := op (SimplexCategory.mk 0)
    let m := op (SimplexCategory.mk 1)
    let row := cotangentTowerRow a b
    ∀ {S : SimplicialObject (Over (Under.mk (a.hom ≫ b.hom)))} (i : S ⟶ Z)
      (V : C) (x y : (S.obj n).left.right.obj (op V))
      (u v : (U.obj m).left.right.obj (op V)),
      let l := i ≫ Functor.whiskerLeft Y (towerAugMap a.hom b.hom)
      let p := (l.app n).left.right.app (op V)
      let d (k : Fin 2) := (U.map (SimplexCategory.δ k).op).left.right.app (op V)
      let g := generator (S.obj n) (op V)
      let q := generator (U.obj m) (op V)
      d 0 u = p x → d 0 v = p y → d 1 u = d 1 v →
      (row.X₂.d (-1) 0).val.app (op V)
        ((towerCochainSection R (U ⋙ F) 1).app (op V) (q u - q v)) =
      (row.f.f 0).val.app (op V)
        ((((towerCochainFunctor R).map (Functor.whiskerRight i F)).f 0).val.app (op V)
          ((towerCochainSection R (S ⋙ F) 0).app (op V) (g x - g y))) := by
  intro Y Z U F n m row S i V x y u v l p d g q hu hv hd
  let k := (i.app n).left.right.app (op V)
  refine (towerBoundary_differential a b V (k x) (k y) u v hu hv hd).trans ?_
  apply congrArg ((row.f.f 0).val.app (op V))
  symm
  refine (congrArg (fun w => w.app (op V) (g x - g y))
    (towerCochainSection_map R (S ⋙ F) (Z ⋙ F) (Functor.whiskerRight i F) 0)).trans ?_
  apply congrArg ((towerCochainSection R (Z ⋙ F) 0).app (op V))
  refine (map_sub ((augmentedModuleMap (i.app n)).app (op V)).hom (g x) (g y)).trans ?_
  exact congrArg₂ (· - ·) (augmentedModuleMap_generator (i.app n) (op V) x)
    (augmentedModuleMap_generator (i.app n) (op V) y)

set_option backward.isDefEq.respectTransparency false in
/-- One homotopy works for all lifted relations in a polynomial tower.
For each relation a middle lift realizes the relative class, its required
differential, and the specified correction modulo boundaries. -/
theorem exists_polynomialTowerCorrection
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    (r : (cotangentTowerRow a b).X₃ ⟶ cotangentCochainComplexOfSheafMap b)
    (hr : IsCotangentTowerComparison a b r) :
    let Y := towerStages a.hom b.hom
    let Z := Y ⋙ towerLeftAug a.hom b.hom
    let F := augmentedDifferentials (a.hom ≫ b.hom)
    let n := op (SimplexCategory.mk 0)
    let L := cotangentCochainComplexOfSheafMap b
    let S := presheafCotangentAugmentedStages a.hom ⋙
      Over.map (Under.homMk b.hom rfl : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom))
    let T := presheafCotangentAugmentedStages (a.hom ≫ b.hom)
    let N := (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj F ⋙ towerCochainFunctor R
    let U := Y ⋙ towerRightAug a.hom b.hom
    let p := Functor.whiskerLeft Y (towerAugMap a.hom b.hom)
    let row := cotangentTowerRow a b
    let D := cotangentCochainComplexOfSheafMap (a ≫ b)
    ∀ (i : S ≅ Z) (j : S ⟶ T) (c : U ⟶ T),
      ∃ H : Homotopy (N.map ((i.hom ≫ p) ≫ c)) (N.map j),
      ∀ (V : C) (s : P.obj.obj (op V)) (x y : (S.obj n).left.right.obj (op V)),
        let aug := (i.hom.app n).left.right ≫ (Y.obj n).hom.left.right
        let g := generator (S.obj n) (op V)
        let q := (j.app n).left.right.app (op V)
        let a₀ := (towerCochainSection R (S ⋙ F) 0).app (op V) (g x - g y)
        b.hom.app (op V) s = 0 → aug.app (op V) x = s → aug.app (op V) y = 0 → q x = q y →
        ∃ m : (row.X₂.X (-1)).val.obj (op V),
          (row.X₂.d (-1) 0).val.app (op V) m =
            (row.f.f 0).val.app (op V) (((N.mapIso i).hom.f 0).val.app (op V) a₀) ∧
          (D.pOpcycles (-1)).val.app (op V) ((H.hom 0 (-1)).val.app (op V) a₀) =
            (D.pOpcycles (-1)).val.app (op V) (((towerMiddleCochainMap a b c).f (-1)).val.app (op V) m) ∧
          ((row.g ≫ r).f (-1) ≫ L.pOpcycles (-1)).val.app (op V) m =
            (L.pOpcycles (-1)).val.app (op V) (cotangentConormalCycleValue b V s) := by
  intro Y Z F n L S T N U p row D i j c
  let l := i.hom ≫ p
  obtain ⟨H, hH⟩ := towerPrism_correction (a ≫ b) S U l c j
    (presheafCotangentAugmentedStages_homotopy a.hom b.hom (l ≫ c) j)
  refine ⟨H, ?_⟩
  intro V s x y aug g q a₀ hs hx hy hxy
  let w := (i.hom.app n).left.right.app (op V)
  obtain ⟨v₁, v₂, h₁, h₂, hd, him⟩ := towerBoundary_image a b r hr V s hs (w x) (w y) hx hy
  let m := op (SimplexCategory.mk 1)
  let d := generator (U.obj m) (op V)
  let a₁ := (towerCochainSection R (U ⋙ F) 1).app (op V) (d v₁ - d v₂)
  exact ⟨a₁, towerBoundary_change a b i.hom V x y v₁ v₂ h₁ h₂ hd,
    hH V x y v₁ v₂ h₁ h₂ hd hxy, him⟩

set_option backward.isDefEq.respectTransparency false in
/-- The signed cone and polynomial quotient have a common resolution compatible with the tower maps, realizing the normalized generator formula. -/
theorem exists_polynomialTowerRoof
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    (r : (cotangentTowerRow a b).X₃ ⟶ cotangentCochainComplexOfSheafMap b)
    (hr : IsCotangentTowerComparison a b r) :
    let Y := towerStages a.hom b.hom
    let Z := Y ⋙ towerLeftAug a.hom b.hom
    let F := augmentedDifferentials (a.hom ≫ b.hom)
    let n := op (SimplexCategory.mk 0)
    let L := cotangentCochainComplexOfSheafMap b
    let S := presheafCotangentAugmentedStages a.hom ⋙
      Over.map (Under.homMk b.hom rfl : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom))
    let T := presheafCotangentAugmentedStages (a.hom ≫ b.hom)
    let N := (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj F ⋙ towerCochainFunctor R
    ∀ (i : S ≅ Z) (j : S ⟶ T) {X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ}
      (u : X ⟶ cotangentCochainComplexOfSheafMap (a ≫ b)) (e : X ≅ N.obj S),
      u = e.hom ≫ N.map j →
      ∃ k : ∀ m, L.homology m ≅ (mappingCone (-u)).homology m,
      (∃ (c : towerStages a.hom b.hom ⋙ towerRightAug a.hom b.hom ⟶
          presheafCotangentAugmentedStages (a.hom ≫ b.hom))
        (W : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) (q : W ⟶ L)
        (t : W ⟶ mappingCone (-u)) (l : (cotangentTowerRow a b).X₂ ⟶ W),
        QuasiIso q ∧ QuasiIso t ∧ l ≫ q = (cotangentTowerRow a b).g ≫ r ∧
        l ≫ t = towerMiddleCochainMap a b c ≫ inr (-u) ∧
        HomologicalComplex.homologyMap q (-1) ≫ (k (-1)).hom =
          HomologicalComplex.homologyMap t (-1)) ∧
      ∀ (V : C) (s : P.obj.obj (op V)) (x y : (S.obj n).left.right.obj (op V))
        (z : (L.homology (-1)).val.obj (op V)),
        let aug := (i.hom.app n).left.right ≫ (Y.obj n).hom.left.right
        let g := generator (S.obj n) (op V)
        let q := (j.app n).left.right.app (op V)
        let D := mappingCone (-u)
        b.hom.app (op V) s = 0 → aug.app (op V) x = s → aug.app (op V) y = 0 → q x = q y →
        (L.pOpcycles (-1)).val.app (op V) (cotangentConormalCycleValue b V s) =
          (L.homologyι (-1)).val.app (op V) z →
        ((k (-1)).hom ≫ D.homologyι (-1)).val.app (op V) z =
          (e.inv.f 0 ≫ (inl (-u)).v 0 (-1) rfl ≫ D.pOpcycles (-1)).val.app (op V)
            ((towerCochainSection R (S ⋙ F) 0).app (op V) (g x - g y)) := by
  intro Y Z F n L S T N i j X u e he
  let U := Y ⋙ towerRightAug a.hom b.hom
  let p := Functor.whiskerLeft Y (towerAugMap a.hom b.hom)
  let l := i.hom ≫ p
  obtain ⟨c⟩ := towerMiddleAugmentedMap a.hom b.hom
  obtain ⟨H, hH⟩ := exists_polynomialTowerCorrection a b r hr i j c
  have hb := towerMiddleCochainMap_quasiIso_of_resolution a b c
  have hq : QuasiIso r := (DerivedCategory.isIso_Q_map_iff_quasiIso _ r).mp
    (towerThirdSheaf_isIso a b r hr)
  have hf : N.map (l ≫ c) = (N.mapIso i).hom ≫ (cotangentTowerRow a b).f ≫
      towerMiddleCochainMap a b c := by
    dsimp only [l]
    rw [N.map_comp, N.map_comp, Category.assoc]
    rfl
  have hbase := @exists_towerRelationRoof C _ J (ringCatSheaf R) _ _
    (N.obj S) X (cotangentCochainComplexOfSheafMap (a ≫ b)) L
    (cotangentTowerRow a b) (cotangentTowerRow_shortExact a b) u
  let i₀ : S ⋙ F ≅ Y ⋙ towerLeftAug a.hom b.hom ⋙ F := Functor.isoWhiskerRight i F
  let I : N.obj S ≅ (cotangentTowerRow a b).X₁ := (towerCochainFunctor R).mapIso i₀
  have hm₁ := hbase I e
  have hm₂ := @hm₁ (towerMiddleCochainMap a b c) r hb hq
  let f₀ : N.obj S ⟶ cotangentCochainComplexOfSheafMap (a ≫ b) := N.map (l ≫ c)
  let g₀ : N.obj S ⟶ cotangentCochainComplexOfSheafMap (a ≫ b) := N.map j
  have ho := @hm₂ f₀ g₀
  have hc := ho H hf he
  obtain ⟨k, hroof, hk⟩ := hc
  refine ⟨k, ⟨c, hroof⟩, ?_⟩
  intro V s x y z aug g q D hs hx hy hxy hz
  obtain ⟨m, hm, hc, him⟩ := hH V s x y hs hx hy hxy
  exact hk V _ m z hm hc (him.trans hz)

/-- The polynomial tower identifies the homology of the relative complex
with that of the negative transfer cone, carrying a normalized relation
to the difference of the two shifted generators. -/
theorem exists_polynomialTowerHomology
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    (r : (cotangentTowerRow a b).X₃ ⟶ cotangentCochainComplexOfSheafMap b)
    (hr : IsCotangentTowerComparison a b r) :
    let Y := towerStages a.hom b.hom
    let Z := Y ⋙ towerLeftAug a.hom b.hom
    let F := augmentedDifferentials (a.hom ≫ b.hom)
    let n := op (SimplexCategory.mk 0)
    let L := cotangentCochainComplexOfSheafMap b
    let S := presheafCotangentAugmentedStages a.hom ⋙
      Over.map (Under.homMk b.hom rfl : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom))
    let T := presheafCotangentAugmentedStages (a.hom ≫ b.hom)
    let N := (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj F ⋙ towerCochainFunctor R
    ∀ (i : S ≅ Z) (j : S ⟶ T) {X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ}
      (u : X ⟶ cotangentCochainComplexOfSheafMap (a ≫ b)) (e : X ≅ N.obj S),
      u = e.hom ≫ N.map j →
      ∃ k : ∀ m, L.homology m ≅ (mappingCone (-u)).homology m,
      ∀ (V : C) (s : P.obj.obj (op V)) (x y : (S.obj n).left.right.obj (op V))
        (z : (L.homology (-1)).val.obj (op V)),
        let aug := (i.hom.app n).left.right ≫ (Y.obj n).hom.left.right
        let g := generator (S.obj n) (op V)
        let q := (j.app n).left.right.app (op V)
        let D := mappingCone (-u)
        b.hom.app (op V) s = 0 → aug.app (op V) x = s → aug.app (op V) y = 0 → q x = q y →
        (L.pOpcycles (-1)).val.app (op V) (cotangentConormalCycleValue b V s) =
          (L.homologyι (-1)).val.app (op V) z →
        ((k (-1)).hom ≫ D.homologyι (-1)).val.app (op V) z =
          (e.inv.f 0 ≫ (inl (-u)).v 0 (-1) rfl ≫ D.pOpcycles (-1)).val.app (op V)
            ((towerCochainSection R (S ⋙ F) 0).app (op V) (g x - g y)) := by
  intro Y Z F n L S T N i j X u e he
  obtain ⟨k, _, hk⟩ := exists_polynomialTowerRoof a b r hr i j u e he
  exact ⟨k, hk⟩
end HodgeAtoms.Stack
