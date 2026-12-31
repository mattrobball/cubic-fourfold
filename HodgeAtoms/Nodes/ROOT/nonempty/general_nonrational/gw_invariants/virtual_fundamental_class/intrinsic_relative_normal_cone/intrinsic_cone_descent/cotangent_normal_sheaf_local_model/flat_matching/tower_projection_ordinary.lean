module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_comparison
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.kappa.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_section
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.left_witness.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_projection_augmentation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_projection_point
import StacksFrontier.LinearAlgebra.ExteriorPower.DerivedSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

public section
open CategoryTheory CategoryTheory.Sheaf AlgebraicTopology Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A projection to a single object coequalizes the two simplicial faces after restriction to degree zero. -/
theorem towerProjection_faces
    {E : Type*} [Category* E] [Abelian E] (T : SimplicialObject E)
    {G : E} :
    let L := (alternatingFaceMapComplex E).obj T
    let X := L.extend ComplexShape.embeddingDownNat
    let e := L.extendXIso ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)
    ∀ (p : X ⟶ (CochainComplex.singleFunctor _ 0).obj G),
      T.δ 0 ≫ e.inv ≫ p.f 0 = T.δ 1 ≫ e.inv ≫ p.f 0 := by
  intro L X e p
  have hz : X.d (-1) 0 ≫ p.f 0 = 0 := by
    rw [← p.comm]
    have h := single_obj_d (ComplexShape.up ℤ) 0 G (-1) 0
    erw [h, Limits.comp_zero]
  rw [← sub_eq_zero, ← Preadditive.sub_comp,
    ← Stacks.AlgebraicTopology.alternatingFaceMapComplex_obj_d_one_zero]
  have h := L.extend_d_eq ComplexShape.embeddingDownNat
    (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)
    (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)
  dsimp only [X] at hz
  rw [h, Category.assoc, Category.assoc] at hz
  exact (cancel_epi (L.extendXIso ComplexShape.embeddingDownNat
    (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).hom).mp (by rw [Limits.comp_zero]; exact hz)


variable {C D : Type 1} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
  [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
  [HasWeakSheafify K AddCommGrpCat.{1}] [K.WEqualsLocallyBijective AddCommGrpCat.{1}]
  {A B : Sheaf J CommRingCat.{1}} {R : Sheaf K CommRingCat.{1}}

  [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf B))]
  [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))]

/-- The tower projection induces a map on ordinary differentials with the prescribed augmentation and values on pulled-back sections. -/
theorem towerProjection_ordinary (t : A ⟶ B) (g : RingedToposMorphism B R)
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      ((ringedInverseImage g.geometric).obj B)))]
    (κ : CotangentTowerPullbackMap t g) :
    let a := (ringedInverseImage g.geometric).map t
    let b := g.structureMap
    let Y := towerStages a.hom b.hom
    let M := Y ⋙ towerLeftAug a.hom b.hom ⋙ PresheafCotangent.augmentedDifferentials (a.hom ≫ b.hom)
    let X := (cotangentTowerRow a b).X₁
    let L := SheafOfModules.restrictScalars.{1}
      ((sheafCompose K (forget₂ CommRingCat RingCat.{1})).map b)
    let n := op (SimplexCategory.mk 0)
    IsCotangentTowerPullbackComparison t g κ →
    ∀ (G : SheafOfModules.{1} (ringCatSheaf R)) (p : X ⟶ (CochainComplex.singleFunctor _ 0).obj G)
      (l : (sheafDifferentialPair a).1 ⟶ L.obj G),
      (∀ (V : D),
        let gen := PresheafCotangent.generator ((towerLeftAug a.hom b.hom).obj (Y.obj n)) (op V)
        let aug := (Y.obj n).hom.left.right.app (op V)
        ∀ y : (Y.obj n).left.left.right.obj (op V),
          ((p.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom).val.app (op V)).hom ((towerCochainSection R M 0).app (op V) (gen y)) =
          (l.val.app (op V)).hom ((sheafDifferentialPair a).2.d (aug y))) →
      ∃ ψ : (modulePullback B R g).obj (sheafDifferentialPair t).1 ⟶ G,
        (ringedToposTotalLeftPullback B R g).map
          (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique t).choose) ≫
          ringedToposSinglePullbackComparison g 0 (sheafDifferentialPair t).1 ≫
          (DerivedCategory.singleFunctor _ 0).map ψ =
          cotangentTowerPullbackDerivedMap t g κ ≫ DerivedCategory.Q.map p ∧
      ∀ (V : C) (U : D)
        (q : (g.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj V))).obj.obj (op U))
        (x : B.obj.obj (op V)),
        (ψ.val.app (op U)).hom (modulePullbackPointValue g _ q ((sheafDifferentialPair t).2.d x)) =
          (l.val.app (op U)).hom ((sheafDifferentialPair a).2.d
            (cotangentPulledBackRingSections g.geometric (𝟙 _) q x)) := by
  intro a b Y M X L n hκ G p l hl
  let T := towerFirstSimplicial t g
  let e := ((alternatingFaceMapComplex _).obj T).extendXIso ComplexShape.embeddingDownNat
    (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)
  let p₀ := p.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom
  let hdeg0 := κ.app n ≫ (moduleDirectImage g).map (e.inv ≫ p₀)
  have hface : T.δ 0 ≫ e.inv ≫ p₀ = T.δ 1 ≫ e.inv ≫ p₀ := by
    simpa only [Category.assoc] using congrArg
      (fun z => z ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom) (towerProjection_faces T p)
  have hstep : ∀ i : Fin 2, (cotangentSimplicialModuleOfSheafMap t).δ i ≫ hdeg0 =
      κ.app (op (SimplexCategory.mk 1)) ≫ (moduleDirectImage g).map (T.δ i ≫ e.inv ≫ p₀) := by
    intro i
    dsimp only [hdeg0, SimplicialObject.δ, n]
    rw [← Category.assoc, κ.naturality (SimplexCategory.δ i).op, Category.assoc]
    dsimp only [Functor.comp_map]
    rw [← (moduleDirectImage g).map_comp]
  obtain ⟨v, hv⟩ := cotangentDegreeZeroAugmentationMap_desc t hdeg0
    (by rw [hstep 0, hstep 1, hface])
  refine ⟨_, towerProjection_augmentation t g κ G p v hv, ?_⟩
  intro V U q x
  rw [← evaluateDirectImageSection_homEquiv, Equiv.apply_symm_apply]
  have hy : (sheafDifferentialPair t).2.d x =
      (cotangentDegreeZeroAugmentationMap t).val.app (op V)
        (cotangentSheafGenerator t 0 V (MvPolynomial.X x)) := by
    rw [cotangentDegreeZeroAugmentationMap_generator t V (MvPolynomial.X x),
      presheafCotangentAugmentedStages_zero_hom_X]
  have hz := congrArg (fun z => (z.val.app (op V)).hom
    (cotangentSheafGenerator t 0 V (MvPolynomial.X x))) hv
  rw [hy]
  refine Eq.trans ?_ (towerProjection_point t g κ hκ G p₀ l hl V U q x)
  exact congrArg _ hz

end HodgeAtoms.Stack
