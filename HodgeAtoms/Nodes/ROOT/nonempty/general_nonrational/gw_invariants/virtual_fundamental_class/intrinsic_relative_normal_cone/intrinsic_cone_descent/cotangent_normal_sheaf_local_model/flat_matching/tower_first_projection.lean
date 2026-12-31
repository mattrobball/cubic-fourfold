module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.simplicial_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.smooth_adjoint
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.variables.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators

public section
open CategoryTheory CategoryTheory.Sheaf AlgebraicTopology Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf J CommRingCat.{w}} {R : Sheaf K CommRingCat.{w}}

/-- A projection on the first tower complex killing boundaries computes
the ordinary derivative on every polynomial lift of a function. -/
theorem towerFirstProjection_sections (t : A ⟶ B) (g : RingedToposMorphism B R)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf
      ((ringedInverseImage g.geometric).obj B)))]
    (G : SheafOfModules.{w} (ringCatSheaf R)) :
    let a := (ringedInverseImage g.geometric).map t
    let b := g.structureMap
    let Y := towerStages a.hom b.hom
    let M := Y ⋙ towerLeftAug a.hom b.hom ⋙ PresheafCotangent.augmentedDifferentials (a.hom ≫ b.hom)
    let X := (cotangentTowerRow a b).X₁
    let L := SheafOfModules.restrictScalars.{w}
      ((sheafCompose K (forget₂ CommRingCat RingCat.{w})).map b)
    let n := op (SimplexCategory.mk 0)
    ∀ (p : X.X 0 ⟶ G), X.d (-1) 0 ≫ p = 0 →
    ∃ v : (sheafDifferentialPair a).1 ⟶ L.obj G,
      ∀ (V : D),
        let gen := PresheafCotangent.generator ((towerLeftAug a.hom b.hom).obj (Y.obj n)) (op V)
        let aug := (Y.obj n).hom.left.right.app (op V)
        Function.Surjective aug ∧
        ∀ y : (Y.obj n).left.left.right.obj (op V),
          (p.val.app (op V)).hom ((towerCochainSection R M 0).app (op V) (gen y)) =
          (v.val.app (op V)).hom ((sheafDifferentialPair a).2.d (aug y)) := by
  intro a b Y M X L n p hp
  obtain ⟨ℓ, e, iℓ, _, _, hℓ, he⟩ := towerFirstSimplicialMapIso t g
  let : L.Additive := ⟨by intros; rfl⟩
  obtain ⟨f, hf, hf₀⟩ := simplicialProjection_restrict L e p hp
  let Z := cotangentCochainComplexOfSheafMap a
  have hZ : Z.d 0 1 = 0 := by
    have : Z.IsStrictlyLE 0 := by
      unfold Z cotangentCochainComplexOfSheafMap
      infer_instance
    exact (Z.isZero_of_isStrictlyLE 0 1 (by decide)).eq_of_tgt _ _
  obtain ⟨v, hv⟩ := homologyToSingleFactor hZ (cotangentDegreeZeroAugmentation_existsUnique a).choose
    (cotangentDegreeZeroAugmentation_existsUnique a).choose_spec.2.1 f hf
  let K₀ := (alternatingFaceMapComplex _).obj (cotangentSimplicialModuleOfSheafMap a)
  let e₀ := (K₀.extendXIso ComplexShape.embeddingDownNat
    (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv
  let Ω := (sheafDifferentialPair a).1
  have haug : e₀ ≫ (cotangentDegreeZeroAugmentation_existsUnique a).choose.f 0 ≫
      (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom = cotangentDegreeZeroAugmentationMap a := by
    apply cotangentDegreeZero_hom_ext a
    intro V x
    have h₁ := (cotangentDegreeZeroAugmentation_existsUnique a).choose_spec.1 V x
    have h₂ := cotangentDegreeZeroAugmentationMap_generator a V (MvPolynomial.X x)
    rw [presheafCotangentAugmentedStages_zero_hom_X] at h₂
    exact h₁.trans h₂.symm
  have hf' : e₀ ≫ f = cotangentDegreeZeroAugmentationMap a ≫ v := by
    erw [hv, ← haug, Category.assoc, Category.assoc]
    rfl
  refine ⟨v, ?_⟩
  intro V gen aug
  let S := presheafCotangentAugmentedStages a.hom
  have hy (r : (S.obj n).left.right.obj (op V)) :
      aug ((ℓ n).app (op V) r) = (S.obj n).hom.right.app (op V) r :=
    congrArg (fun k => k.app (op V) r) (hℓ n)
  constructor
  · intro x
    exact ⟨(ℓ n).app (op V) (MvPolynomial.X x), (hy _).trans
      (presheafCotangentAugmentedStages_zero_hom_X a.hom (op V) x)⟩
  intro y
  have := iℓ n
  obtain ⟨r, rfl⟩ := (ConcreteCategory.bijective_of_isIso ((ℓ n).app (op V))).2 y
  let T := (alternatingFaceMapComplex _).obj (towerFirstSimplicial t g)
  let q := (T.extendXIso ComplexShape.embeddingDownNat
    (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv ≫ p
  have hval := congrArg (fun k => (k.val.app (op V)).hom (cotangentSheafGenerator a 0 V r))
    (hf₀.symm.trans hf')
  rw [towerCochainSection_eq]
  have hx := (cotangentDegreeZeroAugmentationMap_generator a V r).trans
    (congrArg (fun z => (sheafDifferentialPair a).2.d z) (hy r).symm)
  exact (congrArg (q.val.app (op V)).hom (he 0 V r).symm).trans
    (hval.trans (congrArg (v.val.app (op V)).hom hx))

end HodgeAtoms.Stack
