module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.polynomial_relation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chain_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
public section
open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open CategoryTheory.Sheaf
universe w
variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B C : Sheaf J CommRingCat.{w}}
open PresheafCotangent PresheafPolynomial
open AlgebraicTopology CochainComplex CochainComplex.mappingCone

/-- The augmentation of the standard polynomial resolution evaluates the
degree-zero variable indexed by a section at that section. -/
theorem towerAugmentation_variable {E : Type w} [SmallCategory E]
    {A B : Eᵒᵖ ⥤ CommRingCat.{w}} (a : A ⟶ B) (V : E) (x : B.obj (op V)) :
    ((presheafCotangentAugmentedStages a).obj (op (SimplexCategory.mk 0))).hom.right.app
      (op V) (MvPolynomial.X x) = x := by
  let X := Under.mk a
  let U := (forgetFunctor A).obj X
  have h := (homEquiv A U X).apply_symm_apply (𝟙 U)
  let G := (Adjunction.adjunctionOfEquivLeft (homEquiv A) (homEquiv_natural A)).toComonad
  refine (congrArg (fun p => p.right.app (op V) (MvPolynomial.X x))
    (G.simplicialResolutionAugmentation_app_zero X)).trans ?_
  exact congrArg (fun p : U ⟶ U => p.app (op V) x) h

/-- Subtraction on the direct image of a module along a ring map is
ordinary subtraction on the sections of the original module. -/
theorem ringMap_directImage_sub (b : B ⟶ C) (M : SheafOfModules.{w} (ringCatSheaf C))
    (V : Dᵒᵖ) :
    let g := ringedToposMorphismOfRingMap b
    let N := (moduleDirectImage g).obj M
    ∀ x y : N.val.obj V, (show M.val.obj V from (show N.val.obj V from x - y)) =
      (show M.val.obj V from x) - (show M.val.obj V from y) := by
  intro g N x y
  obtain ⟨m, hm⟩ := moduleDirectImage_sectionIso_restrict b g (Iso.refl _) (ringMap_adjMap_app b) M
  refine (hm V (x - y)).symm.trans ?_
  refine (map_sub (m.val.app V).hom x y).trans ?_
  exact congrArg₂ (fun u v : M.val.obj V => u - v) (hm V x) (hm V y)

set_option backward.isDefEq.respectTransparency false in
/-- Under a ring-map adjunction, the inverse comparison carries a
difference of images of generators to the unit applied to their difference. -/
theorem ringMapAdjoint_generatorDiff (b : B ⟶ C)
    {F : SheafOfModules.{w} (ringCatSheaf B) ⥤ SheafOfModules.{w} (ringCatSheaf C)}
    (adj : F ⊣ moduleDirectImage (ringedToposMorphismOfRingMap b))
    {M : SheafOfModules.{w} (ringCatSheaf B)} {N : SheafOfModules.{w} (ringCatSheaf C)}
    (i : F.obj M ≅ N) (V : D) {U : Type*} [AddCommGroup U] {W : Type*} [AddCommGroup W]
    (q : U →+ M.val.obj (op V)) (ρ : W →+ N.val.obj (op V))
    (x y : U) (z t : W)
    (hx : (adj.homEquiv _ _ i.hom).val.app (op V) (q x) = ρ z)
    (hy : (adj.homEquiv _ _ i.hom).val.app (op V) (q y) = ρ t) :
    i.inv.val.app (op V) (ρ (z - t)) = (adj.unit.app M).val.app (op V) (q (x - y)) := by
  let g := ringedToposMorphismOfRingMap b
  let η := (adj.unit.app M).val.app (op V)
  let v := i.inv.val.app (op V)
  have h (a : U) (c : W) (ha : (adj.homEquiv _ _ i.hom).val.app (op V) (q a) = ρ c) :
      v (ρ c) = η (q a) := by
    rw [Adjunction.homEquiv_unit] at ha
    have ht : i.hom.val.app (op V) (η (q a)) = ρ c :=
      (moduleDirectImage_map_app g i.hom (op V) (η (q a))).symm.trans ha
    rw [← ht]
    exact congrArg (fun f => f.val.app (op V) (η (q a))) i.hom_inv_id
  refine (map_sub (v.hom.toAddMonoidHom.comp ρ) z t).trans ?_
  refine (congrArg₂ (· - ·) (h x z hx) (h y t hy)).trans ?_
  refine (ringMap_directImage_sub b (F.obj M) (op V) (η (q x)) (η (q y))).symm.trans ?_
  exact (map_sub (η.hom.toAddMonoidHom.comp q) x y).symm

set_option backward.isDefEq.respectTransparency false in
/-- The inverse cochain comparison sends the change-of-augmentation
generator difference to the pullback unit on the original difference. -/
theorem ringMapCochainIso_inverse_value (a : A ⟶ B) (b : B ⟶ C)
    {L : SheafOfModules.{w} (ringCatSheaf B) ⥤ SheafOfModules.{w} (ringCatSheaf C)}
    [L.Additive] (adj : L ⊣ moduleDirectImage (ringedToposMorphismOfRingMap b)) :
    let f : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom) := Under.homMk b.hom rfl
    let S := presheafCotangentAugmentedStages a.hom ⋙ Over.map f
    let F := augmentedDifferentials (a.hom ≫ b.hom)
    let Sh := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf C).obj)
    let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf C).obj)).unit
    let P := cotangentSimplicialModuleOfSheafMap a
    let Q := (S ⋙ F) ⋙ Sh
    let K := (alternatingFaceMapComplex _).obj P
    let W := (alternatingFaceMapComplex _).obj Q
    let p := ComplexShape.embeddingDownNat
    let h : p.f 0 = 0 := rfl
    let n := op (SimplexCategory.mk 0)
    ∀ (i : (L.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (cotangentCochainComplexOfSheafMap a) ≅ (towerCochainFunctor C).obj (S ⋙ F)),
      (∀ (V : D) (x : (S.obj n).left.right.obj (op V)),
          ((adj.homEquiv _ _ (i.hom.f 0)).val.app (op V))
            ((K.extendXIso p h).inv.val.app (op V) (cotangentSheafGenerator a 0 V x)) =
          (W.extendXIso p h).inv.val.app (op V)
            ((η.app (augmentedModule (S.obj n))).app (op V) (generator (S.obj n) (op V) x))) →
      ∀ (V : D) (x y : (S.obj n).left.right.obj (op V)),
        let d := generator (S.obj n) (op V)
        (i.inv.f 0).val.app (op V)
          ((towerCochainSection C (S ⋙ F) 0).app (op V) (d x - d y)) =
        (adj.unit.app ((cotangentCochainComplexOfSheafMap a).X 0)).val.app (op V)
          ((K.extendXIso p h).inv.val.app (op V)
            (cotangentSheafGenerator a 0 V x - cotangentSheafGenerator a 0 V y)) := by
  intro f S F Sh η P Q K W p h n i hv V x y d
  let E := (HomologicalComplex.eval _ (ComplexShape.up ℤ) 0).mapIso i
  let ρ := ((towerCochainSection C (S ⋙ F) 0).app (op V)).hom.toAddMonoidHom
  let q := ((K.extendXIso p h).inv.val.app (op V)).hom.toAddMonoidHom
  let z (t : (S.obj n).left.right.obj (op V)) := cotangentSheafGenerator a 0 V t
  have he (t) : (adj.homEquiv _ _ (i.hom.f 0)).val.app (op V) (q (z t)) = ρ (d t) := by
    refine (hv V t).trans ?_
    unfold ρ
    rw [towerCochainSection_eq]
    rfl
  exact ringMapAdjoint_generatorDiff b adj (M := (cotangentCochainComplexOfSheafMap a).X 0)
    (N := ((towerCochainFunctor C).obj (S ⋙ F)).X 0) E V q ρ
    (z x) (z y) (d x) (d y) (he x) (he y)

set_option backward.isDefEq.respectTransparency false in
/-- The cone of the negative composition chain map and the relative cotangent complex admit a common resolution respecting both maps out of the middle of the tower and the degree minus one relation class. -/
theorem exists_ringMapConeRoof (a : A ⟶ B) (b : B ⟶ C)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))] :
    let g := ringedToposMorphismOfRingMap b
    let adj := modulePullbackDirectImageAdjunction B C g
    let K := (alternatingFaceMapComplex _).obj (cotangentSimplicialModuleOfSheafMap a)
    let e₀ := (K.extendXIso ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv
    let L := cotangentCochainComplexOfSheafMap b
    let u := ringedCotangentCompositionChainMap a b
    let T := mappingCone (-u)
    let η := adj.unit.app ((cotangentCochainComplexOfSheafMap a).X 0)
    ∃ k : ∀ m, L.homology m ≅ T.homology m,
      (∃ (r : (cotangentTowerRow a b).X₃ ⟶ L) (c : towerStages a.hom b.hom ⋙ towerRightAug a.hom b.hom ⟶
          presheafCotangentAugmentedStages (a.hom ≫ b.hom))
        (W : CochainComplex (SheafOfModules.{w} (ringCatSheaf C)) ℤ) (q : W ⟶ L)
        (t : W ⟶ mappingCone (-u)) (l : (cotangentTowerRow a b).X₂ ⟶ W),
        IsCotangentTowerComparison a b r ∧ QuasiIso q ∧ QuasiIso t ∧ l ≫ q = (cotangentTowerRow a b).g ≫ r ∧
        l ≫ t = towerMiddleCochainMap a b c ≫ inr (-u) ∧
        HomologicalComplex.homologyMap q (-1) ≫ (k (-1)).hom =
          HomologicalComplex.homologyMap t (-1)) ∧
      ∀ (V : D) (s : B.obj.obj (op V)) (z : (L.homology (-1)).val.obj (op V)),
      b.hom.app (op V) s = 0 →
      (L.pOpcycles (-1)).val.app (op V) (cotangentConormalCycleValue b V s) =
        (L.homologyι (-1)).val.app (op V) z →
      ((k (-1)).hom ≫ T.homologyι (-1)).val.app (op V) z =
        ((inl (-u)).v 0 (-1) rfl ≫ T.pOpcycles (-1)).val.app (op V)
          (η.val.app (op V) (e₀.val.app (op V)
            (cotangentSheafGenerator a 0 V (MvPolynomial.X s) -
             cotangentSheafGenerator a 0 V (MvPolynomial.X (0 : B.obj.obj (op V)))))) := by
  intro g adj K e₀ L u T η
  let : (modulePullback B C g).Additive := (modulePullback_preserves_kflat_and_quasi_iso B C g).choose
  obtain ⟨r, hr⟩ := exists_cotangentTowerComparison a b
  obtain ⟨i, j, hi, hj, hjx⟩ := towerAugmentedLifts a.hom b.hom
  obtain ⟨e, he, hv⟩ := exists_ringMapCochainIso a b j hj
  obtain ⟨k, ⟨c, W, q₁, t, l, hroof⟩, hk⟩ := exists_polynomialTowerRoof a b r hr i j u e he
  refine ⟨k, ⟨r, c, W, q₁, t, l, hr, hroof⟩, ?_⟩
  intro V s z hs hz
  let n := op (SimplexCategory.mk 0)
  let S := presheafCotangentAugmentedStages a.hom ⋙
    Over.map (Under.homMk b.hom rfl : Under.mk a.hom ⟶ Under.mk (a.hom ≫ b.hom))
  let Y := towerStages a.hom b.hom
  let F := augmentedDifferentials (a.hom ≫ b.hom)
  let aug := (i.hom.app n).left.right ≫ (Y.obj n).hom.left.right
  let x (t : B.obj.obj (op V)) : (S.obj n).left.right.obj (op V) := MvPolynomial.X t
  have ha (t) : aug.app (op V) (x t) = t :=
    (congrArg (fun p => p.app (op V) (x t)) (hi n)).trans (towerAugmentation_variable a.hom V t)
  have hq : (j.app n).left.right.app (op V) (x s) = (j.app n).left.right.app (op V) (x 0) := by
    refine (hjx V s).trans (Eq.trans ?_ (hjx V 0).symm)
    rw [hs, map_zero]
  refine (hk V s (x s) (x 0) z hs (ha s) (ha 0) hq hz).trans ?_
  let p := (inl (-u)).v 0 (-1) rfl ≫ T.pOpcycles (-1)
  apply congrArg (p.val.app (op V))
  exact ringMapCochainIso_inverse_value a b adj e hv V (x s) (x 0)

/-- For the negative cone of the chosen composition chain map, homology
is the relative cotangent homology. The normalized class of a relation
is the positive shifted difference of its two variable differentials. -/
theorem exists_ringMapConeHomology (a : A ⟶ B) (b : B ⟶ C)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf C))] :
    let g := ringedToposMorphismOfRingMap b
    let adj := modulePullbackDirectImageAdjunction B C g
    let K := (alternatingFaceMapComplex _).obj (cotangentSimplicialModuleOfSheafMap a)
    let e₀ := (K.extendXIso ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv
    let L := cotangentCochainComplexOfSheafMap b
    let u := ringedCotangentCompositionChainMap a b
    let T := mappingCone (-u)
    let η := adj.unit.app ((cotangentCochainComplexOfSheafMap a).X 0)
    ∃ k : ∀ m, L.homology m ≅ T.homology m,
      ∀ (V : D) (s : B.obj.obj (op V)) (z : (L.homology (-1)).val.obj (op V)),
      b.hom.app (op V) s = 0 →
      (L.pOpcycles (-1)).val.app (op V) (cotangentConormalCycleValue b V s) =
        (L.homologyι (-1)).val.app (op V) z →
      ((k (-1)).hom ≫ T.homologyι (-1)).val.app (op V) z =
        ((inl (-u)).v 0 (-1) rfl ≫ T.pOpcycles (-1)).val.app (op V)
          (η.val.app (op V) (e₀.val.app (op V)
            (cotangentSheafGenerator a 0 V (MvPolynomial.X s) -
             cotangentSheafGenerator a 0 V (MvPolynomial.X (0 : B.obj.obj (op V)))))) := by
  intro g adj K e₀ L u T η
  with_reducible exact Exists.imp (fun _ h => h.2) (exists_ringMapConeRoof a b)
end HodgeAtoms.Stack
