module

public import HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
import all HodgeAtoms.Nodes.Concepts.cotangent_tower_pullback_derived_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.smooth_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison

public section

open CategoryTheory Opposite HomologicalComplex
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf J CommRingCat.{w}} {R : Sheaf K CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Abstract form of `towerChainMap_f0`: the degree-zero component of
`mapExtendCanonicalIso` followed by the extension of the alternating-face
cochain map is computed by the extend isomorphisms and the degree-zero
component of the simplicial map. Stated over free variables so the
computation does not unfold concrete cotangent constructions. -/
theorem towerChainMap_f0_aux {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Limits.HasZeroObject C] [Limits.HasZeroObject D]
    (F : C ⥤ D) [F.Additive] (s : SimplicialObject C) {T : SimplicialObject D}
    (lSimp : s ⋙ F ⟶ T) :
    ((HomologicalComplex.mapExtendCanonicalIso F
        ((AlgebraicTopology.alternatingFaceMapComplex _).obj s)
        ComplexShape.embeddingDownNat).hom ≫
      (ComplexShape.embeddingDownNat.extendFunctor _).map
        (((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F).app
            s).hom ≫
          (AlgebraicTopology.alternatingFaceMapComplex _).map lSimp)).f 0 =
    F.map (((AlgebraicTopology.alternatingFaceMapComplex _).obj s).extendXIso
        ComplexShape.embeddingDownNat (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).hom ≫
      lSimp.app (op (SimplexCategory.mk 0)) ≫
      (((AlgebraicTopology.alternatingFaceMapComplex _).obj T).extendXIso
        ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv := by
  have h0 : ComplexShape.embeddingDownNat.f 0 = 0 := rfl
  have hE0 : (((AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso
      F).app s).hom).f 0 = 𝟙 _ :=
    AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso_hom_app_f F s 0
  dsimp only [ComplexShape.Embedding.extendFunctor]
  rw [HomologicalComplex.comp_f,
    HomologicalComplex.mapExtendCanonicalIso_hom_f F _ _ h0,
    HomologicalComplex.extendMap_f _ _ h0, HomologicalComplex.comp_f, hE0,
    AlgebraicTopology.alternatingFaceMapComplex_map_f]
  erw [Category.id_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- The degree-zero component of the cochain map underlying the tower
pullback derived map of `κ` is the pullback of the source extend
isomorphism, followed by the simplicial transpose of `κ` in degree zero,
followed by the inverse of the target extend isomorphism. -/
theorem towerChainMap_f0 (t : A ⟶ B) (g : RingedToposMorphism B R)
    (κ : CotangentTowerPullbackMap t g) :
    let F := modulePullback B R g
    let adj : F ⊣ moduleDirectImage g := modulePullbackDirectImageAdjunction B R g
    letI : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B R g).choose
    let s := cotangentSimplicialModuleOfSheafMap t
    let lSimp : s ⋙ F ⟶ towerFirstSimplicial t g :=
      ((adj.whiskerRight _).homEquiv s (towerFirstSimplicial t g)).symm κ
    let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
    let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
    let mCh := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map lSimp
    let nn : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (cotangentCochainComplexOfSheafMap t) ⟶
        (cotangentTowerRow ((ringedInverseImage g.geometric).map t) g.structureMap).X₁ :=
      (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
        (ComplexShape.embeddingDownNat.extendFunctor _).map mCh
    nn.f 0 = F.map (L.extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).hom ≫
      lSimp.app (op (SimplexCategory.mk 0)) ≫
      (((AlgebraicTopology.alternatingFaceMapComplex _).obj
        (towerFirstSimplicial t g)).extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv := by
  intro F adj s lSimp E L mCh nn
  let _ : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B R g).choose
  exact towerChainMap_f0_aux F s lSimp

/-- Abstract form of `towerProjection_final`: over free variables, the
equation supplied by `smoothProjection_augmentation` transports along the
identifications of the derived tower map and of the single pullback
comparison. Stated over free variables so the application does not unfold
concrete cotangent constructions. -/
theorem towerProjection_final_aux
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    {F : A ⥤ B} [F.Additive] {R : B ⥤ A} (adj : F ⊣ R)
    (L : DerivedCategory A ⥤ DerivedCategory B)
    (α : DerivedCategory.Q ⋙ L ⟶
      F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    {K : CochainComplex A ℤ} {Ω : A} {G : B} {X₁ : CochainComplex B ℤ}
    (a : K ⟶ (CochainComplex.singleFunctor A 0).obj Ω)
    (nn : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶ X₁)
    (p : X₁ ⟶ (CochainComplex.singleFunctor B 0).obj G)
    (v : Ω ⟶ R.obj G)
    (ζ : L.obj (DerivedCategory.Q.obj K) ⟶ DerivedCategory.Q.obj X₁)
    (singleComp : L.obj ((DerivedCategory.singleFunctor A 0).obj Ω) ⟶
      (DerivedCategory.singleFunctor B 0).obj (F.obj Ω))
    (hdef : ζ = α.app K ≫ DerivedCategory.Q.map nn)
    (hsingle : singleComp = derivedSingleCochainComparison F L α 0 Ω)
    (ht : adj.homEquiv (K.X 0) G
        ((nn.f 0 ≫ p.f 0) ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom) =
      a.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom ≫ v) :
    L.map (DerivedCategory.Q.map a) ≫ singleComp ≫
        (DerivedCategory.singleFunctor B 0).map ((adj.homEquiv Ω G).symm v) =
      ζ ≫ DerivedCategory.Q.map p := by
  have hsmooth := smoothProjection_augmentation adj L α a (nn ≫ p) v ht
  rw [hdef, hsingle]
  exact hsmooth.trans (by simp only [Functor.map_comp, Category.assoc])

/-- Given the degree-zero mate equation, the
derived augmentation equation for the tower pullback derived map of `κ`
follows by the smooth projection augmentation lemma. -/
theorem towerProjection_final (t : A ⟶ B) (g : RingedToposMorphism B R)
    (κ : CotangentTowerPullbackMap t g) :
    let F := modulePullback B R g
    let adj : F ⊣ moduleDirectImage g := modulePullbackDirectImageAdjunction B R g
    letI : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B R g).choose
    let s := cotangentSimplicialModuleOfSheafMap t
    let lSimp : s ⋙ F ⟶ towerFirstSimplicial t g :=
      ((adj.whiskerRight _).homEquiv s (towerFirstSimplicial t g)).symm κ
    let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
    let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
    let mCh := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map lSimp
    let nn : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (cotangentCochainComplexOfSheafMap t) ⟶
        (cotangentTowerRow ((ringedInverseImage g.geometric).map t) g.structureMap).X₁ :=
      (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
        (ComplexShape.embeddingDownNat.extendFunctor _).map mCh
    ∀ (G : SheafOfModules.{w} (ringCatSheaf R))
      (p : (cotangentTowerRow ((ringedInverseImage g.geometric).map t)
          g.structureMap).X₁ ⟶ (CochainComplex.singleFunctor _ 0).obj G)
      (v : (sheafDifferentialPair t).1 ⟶ (moduleDirectImage g).obj G),
      adj.homEquiv
          ((cotangentCochainComplexOfSheafMap t).X 0) G
          ((nn.f 0 ≫ p.f 0) ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom) =
        ((cotangentDegreeZeroAugmentation_existsUnique t).choose).f 0 ≫
          (singleObjXSelf (ComplexShape.up ℤ) 0 (sheafDifferentialPair t).1).hom ≫
          v →
      (ringedToposTotalLeftPullback B R g).map
          (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique t).choose) ≫
        ringedToposSinglePullbackComparison g 0 (sheafDifferentialPair t).1 ≫
        (DerivedCategory.singleFunctor _ 0).map
          ((adj.homEquiv _ _).symm v) =
      cotangentTowerPullbackDerivedMap t g κ ≫ DerivedCategory.Q.map p := by
  intro F adj s lSimp E L mCh nn G p v ht
  let _ : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B R g).choose
  have h := @towerProjection_final_aux
    (SheafOfModules.{w} (ringCatSheaf B)) (SheafOfModules.{w} (ringCatSheaf R))
    _ _ _ _ _ _ F _ (moduleDirectImage g) adj
    (ringedToposTotalLeftPullback B R g)
    (CategoryTheory.Sheaf.ringedToposPullbackCochainComparison B R g)
    (cotangentCochainComplexOfSheafMap t) (sheafDifferentialPair t).1 G
    (cotangentTowerRow ((ringedInverseImage g.geometric).map t) g.structureMap).X₁
    (cotangentDegreeZeroAugmentation_existsUnique t).choose nn p v
    (cotangentTowerPullbackDerivedMap t g κ)
    (ringedToposSinglePullbackComparison g 0 (sheafDifferentialPair t).1)
  have h1 := h rfl
  have h2 := h1 rfl
  with_reducible exact h2 ht

/-- Naturality of the adjunction transports a degree-zero mate equation through the comparison maps of the two complexes. -/
theorem towerProjection_mate {A B : Type*} [Category* A] [Category* B]
    {F : A ⥤ B} {R : B ⥤ A} (adj : F ⊣ R)
    {X X' Z Ω : A} {Y Y' W G : B}
    (a : X ⟶ X') (b : Y' ⟶ Y) (c : X' ⟶ Ω) (l : F.obj X' ⟶ Y')
    (k : X' ⟶ R.obj Y') (u : F.obj X ⟶ Y) (p : Y ⟶ W) (q : W ⟶ G)
    (z : X ⟶ Z) (r : Z ⟶ Ω) (v : Ω ⟶ R.obj G)
    (hl : l = (adj.homEquiv _ _).symm k)
    (hu : u = F.map a ≫ l ≫ b) (hc : a ≫ c = z ≫ r)
    (hv : c ≫ v = k ≫ R.map (b ≫ p ≫ q)) :
    adj.homEquiv X G ((u ≫ p) ≫ q) = z ≫ r ≫ v := by
  rw [hu, hl, Category.assoc, Category.assoc, Category.assoc,
    adj.homEquiv_naturality_left, adj.homEquiv_naturality_right,
    Equiv.apply_symm_apply, ← hv, ← Category.assoc, hc, Category.assoc]

/-- The tower pullback derived map of `κ` commutes with the degree-zero
augmentations: after derived pullback, the augmentation of the cotangent
complex of `t` followed by the single pullback comparison and the derived
single functor of the adjoint of `v` is the tower derived map followed by
the derived class of `p`, whenever `v` is the degree-zero mate of `p`
through `κ`. -/
theorem towerProjection_augmentation (t : A ⟶ B) (g : RingedToposMorphism B R)
    (κ : CotangentTowerPullbackMap t g) :
    let X := (cotangentTowerRow ((ringedInverseImage g.geometric).map t) g.structureMap).X₁
    let Ω := (sheafDifferentialPair t).1
    let n := op (SimplexCategory.mk 0)
    let e₀ := ((AlgebraicTopology.alternatingFaceMapComplex _).obj
        (towerFirstSimplicial t g)).extendXIso ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)
    ∀ (G : SheafOfModules.{w} (ringCatSheaf R))
      (p : X ⟶ (CochainComplex.singleFunctor _ 0).obj G)
      (v : Ω ⟶ (moduleDirectImage g).obj G),
      cotangentDegreeZeroAugmentationMap t ≫ v =
        κ.app n ≫ (moduleDirectImage g).map
          (e₀.inv ≫ p.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom) →
      (ringedToposTotalLeftPullback B R g).map
          (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique t).choose) ≫
        ringedToposSinglePullbackComparison g 0 Ω ≫
        (DerivedCategory.singleFunctor _ 0).map
          (((modulePullbackDirectImageAdjunction B R g).homEquiv _ _).symm v) =
      cotangentTowerPullbackDerivedMap t g κ ≫ DerivedCategory.Q.map p := by
  intro X Ω n e₀ G p v hv
  let F := modulePullback B R g
  let adj : F ⊣ moduleDirectImage g := modulePullbackDirectImageAdjunction B R g
  let _ : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso B R g).choose
  let s := cotangentSimplicialModuleOfSheafMap t
  let lSimp : s ⋙ F ⟶ towerFirstSimplicial t g :=
    ((adj.whiskerRight _).homEquiv s (towerFirstSimplicial t g)).symm κ
  let E := AlgebraicTopology.alternatingFaceMapComplexCompMapHomologicalComplexIso F
  let L := (AlgebraicTopology.alternatingFaceMapComplex _).obj s
  let mCh := (E.app s).hom ≫ (AlgebraicTopology.alternatingFaceMapComplex _).map lSimp
  let K₁ := cotangentCochainComplexOfSheafMap.{w} t
  let aug := (cotangentDegreeZeroAugmentation_existsUnique t).choose
  let nn : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K₁ ⟶ X :=
    (HomologicalComplex.mapExtendCanonicalIso F L ComplexShape.embeddingDownNat).hom ≫
      (ComplexShape.embeddingDownNat.extendFunctor _).map mCh
  have hl0 : lSimp.app n = (adj.homEquiv _ _).symm (κ.app n) := by
    dsimp only [lSimp]
    rw [Adjunction.homEquiv_counit]
    simp [Adjunction.whiskerRight]
    rfl
  have hn0 := towerChainMap_f0 t g κ
  have haug : (L.extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv ≫ aug.f 0 ≫
      (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom =
      cotangentDegreeZeroAugmentationMap t := by
    apply cotangentDegreeZero_hom_ext t
    intro V x
    have h₁ := (cotangentDegreeZeroAugmentation_existsUnique t).choose_spec.1 V x
    have h₂ := cotangentDegreeZeroAugmentationMap_generator t V (MvPolynomial.X x)
    rw [presheafCotangentAugmentedStages_zero_hom_X] at h₂
    exact h₁.trans h₂.symm
  have key : (L.extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).hom ≫
      cotangentDegreeZeroAugmentationMap t =
      aug.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom := by
    rw [← haug]
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hm := @towerProjection_mate (SheafOfModules.{w} (ringCatSheaf B))
    (SheafOfModules.{w} (ringCatSheaf R)) _ _ F (moduleDirectImage g) adj
    (K₁.X 0) (s.obj n) ((CochainComplex.singleFunctor _ 0).obj Ω |>.X 0) Ω
    (X.X 0) ((towerFirstSimplicial t g).obj n)
    ((CochainComplex.singleFunctor _ 0).obj G |>.X 0) G
    (L.extendXIso ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).hom
    e₀.inv (cotangentDegreeZeroAugmentationMap t) (lSimp.app n) (κ.app n)
    (nn.f 0) (p.f 0) (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom (aug.f 0)
    (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom v hl0 hn0 key hv
  refine towerProjection_final t g κ G p v ?_
  with_reducible exact hm

end HodgeAtoms.Stack
