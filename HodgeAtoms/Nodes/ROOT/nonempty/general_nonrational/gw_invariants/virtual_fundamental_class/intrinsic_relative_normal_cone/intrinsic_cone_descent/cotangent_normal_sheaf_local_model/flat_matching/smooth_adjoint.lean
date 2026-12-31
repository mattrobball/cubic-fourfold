module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.smooth_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.smooth_generator

public section
open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- The adjoint of the top component of a chain projection kills incoming
boundaries, so it factors through any degree-zero cohomology augmentation. -/
theorem smoothProjection_adjoint {E T : Type*} [Category* E] [Category* T]
    [Abelian E] [Abelian T] [HasDerivedCategory.{w} E]
    {F : E ⥤ T} {R : T ⥤ E} [F.Additive] (adj : F ⊣ R)
    {X : CochainComplex E ℤ} (hX : X.d 0 1 = 0)
    {M : E} {G : T} (a : X ⟶ (CochainComplex.singleFunctor E 0).obj M)
    (ha : IsIso ((DerivedCategory.homologyFunctor E 0).map (DerivedCategory.Q.map a)))
    (p : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj X ⟶
      (CochainComplex.singleFunctor T 0).obj G) :
    ∃ t : M ⟶ R.obj G,
      adj.homEquiv (X.X 0) G (p.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom) =
        a.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 M).hom ≫ t := by
  apply homologyToSingleFactor hX a ha
  intro i _
  have h : F.map (X.d i 0) ≫ p.f 0 = 0 := by
    refine (p.comm i 0).symm.trans ?_
    change p.f i ≫ ((single T (ComplexShape.up ℤ) 0).obj G).d i 0 = 0
    rw [single_obj_d, comp_zero]
  have hz := adj.homEquiv_naturality_left (0 : X.X i ⟶ X.X 0)
    (p.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom)
  rw [F.map_zero, zero_comp, zero_comp] at hz
  rw [← adj.homEquiv_naturality_left, ← Category.assoc, h, zero_comp]
  exact hz

/-- A pulled cotangent projection acts on sections by a single map on ordinary
differentials. The factorization specifies this map before evaluating it. -/
theorem smoothProjection_sections
    {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B C : Sheaf J CommRingCat.{w}} (α : A ⟶ B)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    {F : SheafOfModules.{w} (ringCatSheaf B) ⥤ SheafOfModules.{w} (ringCatSheaf C)}
    {R : SheafOfModules.{w} (ringCatSheaf C) ⥤ SheafOfModules.{w} (ringCatSheaf B)}
    [F.Additive] (adj : F ⊣ R) {G : SheafOfModules.{w} (ringCatSheaf C)} :
    let L := cotangentCochainComplexOfSheafMap α
    let Ω := (sheafDifferentialPair α).1
    let aug := (cotangentDegreeZeroAugmentation_existsUnique α).choose
    let flatB := SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let flatC := SheafOfModules.toSheaf (ringCatSheaf C) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    ∀ (p : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L ⟶
      (CochainComplex.singleFunctor _ 0).obj G),
    let p₀ := p.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom
    ∃ t : Ω ⟶ R.obj G,
      adj.homEquiv (L.X 0) G p₀ = aug.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom ≫ t ∧
      ∀ (u : R ⋙ flatB ≅ flatC) (V : D) (x y : B.obj.obj (op V)),
        let e₀ := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
            (cotangentSimplicialModuleOfSheafMap α)).extendXIso ComplexShape.embeddingDownNat
              (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv
        let ξ := e₀.val.app (op V)
          (cotangentSheafGenerator α 0 V (MvPolynomial.X x) -
            cotangentSheafGenerator α 0 V (MvPolynomial.X y))

        p₀.val.app (op V) ((u.hom.app (F.obj (L.X 0))).hom.app (op V)
          ((flatB.map (adj.unit.app (L.X 0))).hom.app (op V) ξ)) =
        (u.hom.app G).hom.app (op V) (t.val.app (op V)
          ((sheafDifferentialPair α).2.d x - (sheafDifferentialPair α).2.d y)) := by
  intro L Ω aug flatB flatC p p₀
  have hL : L.d 0 1 = 0 := by
    have : L.IsStrictlyLE 0 := by
      unfold L cotangentCochainComplexOfSheafMap
      infer_instance
    exact (L.isZero_of_isStrictlyLE 0 1 (by decide)).eq_of_tgt _ _
  obtain ⟨t, ht⟩ := smoothProjection_adjoint adj hL aug
    (cotangentDegreeZeroAugmentation_existsUnique α).choose_spec.2.1 p
  refine ⟨t, ht, ?_⟩
  intro u V x y e₀ ξ
  exact (ringMapAdjoint_section adj p₀ u V ξ).trans
    (congrArg ((u.hom.app G).hom.app (op V)) (smoothProjection_generator α _ t ht V x y))

end HodgeAtoms.Stack
