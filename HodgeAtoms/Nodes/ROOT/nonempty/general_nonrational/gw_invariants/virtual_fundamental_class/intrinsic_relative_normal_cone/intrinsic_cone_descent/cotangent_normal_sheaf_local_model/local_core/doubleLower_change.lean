module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.doubleLower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.cochain_double_choose_eq

public noncomputable section
open CategoryTheory Limits
namespace HodgeAtoms.Stack.CotangentLocal
universe t

/-- Transporting the derived square through the exact restriction and
forgetful functors: the two-step lower transport agrees with the given
morphism after the canonical derived comparison for the composite. -/
theorem doubleLower_change
    {A B E : Type*} [Category* A] [Category* B] [Category* E]
    [Abelian A] [Abelian B] [Abelian E]
    [HasDerivedCategory.{t} B] [HasDerivedCategory.{t} E]
    (F : A ⥤ B) [F.Additive] (W : B ⥤ E) [W.Additive]
    [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    (H : A ⥤ E) [H.Additive] (h : H = F ⋙ W)
    (d : Arrow A) {K L : CochainComplex A ℤ} (π : K ⟶ L)
    (i : (cochainDoubleFunctor A 0).obj d ⟶ L)
    (a : Arrow B) (b : Arrow E) (s : b ⟶ W.mapArrow.obj a) :
    let Fc := F.mapHomologicalComplex (ComplexShape.up ℤ)
    let Hc := H.mapHomologicalComplex (ComplexShape.up ℤ)
    let G := cochainDoubleFunctor B 0 ⋙ DerivedCategory.Q
    let D := cochainDoubleFunctor E 0 ⋙ DerivedCategory.Q
    let e := (eqToIso (congrArg Functor.mapArrow h)).app d
    let k : Hc.obj K ≅ (W.mapHomologicalComplex (ComplexShape.up ℤ)).obj (Fc.obj K) :=
      eqToIso (by subst H; rfl)
    let u := D.map s ≫ (derivedTwoTermRestrictionIso W 0 (a := a) (Iso.refl _)).hom
    ∀ (φ : G.obj a ⟶ G.obj (F.mapArrow.obj d)) (ψ : D.obj b ⟶ D.obj (H.mapArrow.obj d))
      (θ : G.obj a ⟶ DerivedCategory.Q.obj (Fc.obj K))
      (η : D.obj b ⟶ DerivedCategory.Q.obj (Hc.obj K)),
    φ ≫ DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso F 0).hom.app d ≫ Fc.map i) =
      θ ≫ DerivedCategory.Q.map (Fc.map π) →
    ψ ≫ DerivedCategory.Q.map ((cochainDoubleFunctorMapComplexIso H 0).hom.app d ≫ Hc.map i) =
      η ≫ DerivedCategory.Q.map (Hc.map π) →
    (∀ (y z : D.obj b ⟶ W.mapDerivedCategory.obj (G.obj (F.mapArrow.obj d))),
      y ≫ W.mapDerivedCategory.map (DerivedCategory.Q.map
        ((cochainDoubleFunctorMapComplexIso F 0).hom.app d ≫ Fc.map i)) =
      z ≫ W.mapDerivedCategory.map (DerivedCategory.Q.map
        ((cochainDoubleFunctorMapComplexIso F 0).hom.app d ≫ Fc.map i)) → y = z) →
    u ≫ W.mapDerivedCategory.map θ ≫ W.mapDerivedCategoryFactors.hom.app (Fc.obj K) =
      η ≫ DerivedCategory.Q.map k.hom →
    D.map s ≫ (derivedTwoTermRestrictionIso W 0 (a := a) (Iso.refl _)).hom ≫
      W.mapDerivedCategory.map φ ≫ (derivedTwoTermRestrictionIso W 0 e).inv = ψ := by
  subst h
  intro Fc Hc G D e k u φ ψ θ η hφ hψ hcancel hu
  have he : e = Iso.refl _ := rfl
  have hk : k.hom = 𝟙 _ := rfl
  have hmapcomp : ∀ {X Y : CochainComplex A ℤ} (π' : X ⟶ Y),
      ((F ⋙ W).mapHomologicalComplex (ComplexShape.up ℤ)).map π' =
        (W.mapHomologicalComplex (ComplexShape.up ℤ)).map (Fc.map π') := by
    intro X Y π'
    rfl
  rw [← Category.assoc, ← Category.assoc]
  show (u ≫ W.mapDerivedCategory.map φ) ≫ (derivedTwoTermRestrictionIso W 0 e).inv = ψ
  rw [Iso.comp_inv_eq]
  apply hcancel
  apply (cancel_mono (W.mapDerivedCategoryFactors.hom.app (Fc.obj L))).mp
  have hφside : ((u ≫ W.mapDerivedCategory.map φ) ≫
        W.mapDerivedCategory.map (DerivedCategory.Q.map
          ((cochainDoubleFunctorMapComplexIso F 0).hom.app d ≫ Fc.map i))) ≫
        W.mapDerivedCategoryFactors.hom.app (Fc.obj L) =
      η ≫ DerivedCategory.Q.map (Hc.map π) := by
    calc ((u ≫ W.mapDerivedCategory.map φ) ≫
          W.mapDerivedCategory.map (DerivedCategory.Q.map
            ((cochainDoubleFunctorMapComplexIso F 0).hom.app d ≫ Fc.map i))) ≫
          W.mapDerivedCategoryFactors.hom.app (Fc.obj L)
        = u ≫ ((W.mapDerivedCategory.map φ ≫
            W.mapDerivedCategory.map (DerivedCategory.Q.map
              ((cochainDoubleFunctorMapComplexIso F 0).hom.app d ≫ Fc.map i))) ≫
            W.mapDerivedCategoryFactors.hom.app (Fc.obj L)) := by
          simp only [Category.assoc]
      _ = u ≫ ((W.mapDerivedCategory.map
            (θ ≫ DerivedCategory.Q.map (Fc.map π))) ≫
            W.mapDerivedCategoryFactors.hom.app (Fc.obj L)) := by
          rw [← Functor.map_comp, hφ]
      _ = u ≫ ((W.mapDerivedCategory.map θ ≫
            W.mapDerivedCategory.map (DerivedCategory.Q.map (Fc.map π))) ≫
            W.mapDerivedCategoryFactors.hom.app (Fc.obj L)) := by
          rw [Functor.map_comp]
      _ = u ≫ (W.mapDerivedCategory.map θ ≫
            (W.mapDerivedCategory.map (DerivedCategory.Q.map (Fc.map π)) ≫
              W.mapDerivedCategoryFactors.hom.app (Fc.obj L))) := by
          simp only [Category.assoc]
      _ = u ≫ (W.mapDerivedCategory.map θ ≫
            (W.mapDerivedCategoryFactors.hom.app (Fc.obj K) ≫
              DerivedCategory.Q.map
                ((W.mapHomologicalComplex (ComplexShape.up ℤ)).map (Fc.map π)))) := by
          rw [CategoryTheory.Functor.mapDerivedCategoryFactors_hom_naturality W (Fc.map π)]
      _ = (u ≫ W.mapDerivedCategory.map θ ≫
            W.mapDerivedCategoryFactors.hom.app (Fc.obj K)) ≫
            DerivedCategory.Q.map
              ((W.mapHomologicalComplex (ComplexShape.up ℤ)).map (Fc.map π)) := by
          simp only [Category.assoc]
      _ = η ≫ DerivedCategory.Q.map (Hc.map π) := by
          rw [hu, hk, CategoryTheory.Functor.map_id, Category.comp_id, ← hmapcomp π]
  have hψside : ((ψ ≫ (derivedTwoTermRestrictionIso W 0 e).hom) ≫
        W.mapDerivedCategory.map (DerivedCategory.Q.map
          ((cochainDoubleFunctorMapComplexIso F 0).hom.app d ≫ Fc.map i))) ≫
        W.mapDerivedCategoryFactors.hom.app (Fc.obj L) =
      η ≫ DerivedCategory.Q.map (Hc.map π) := by
    have hhom : (derivedTwoTermRestrictionIso W 0 e).hom =
        DerivedCategory.Q.map
          ((cochainDoubleFunctorMapComplexIso W 0).hom.app (F.mapArrow.obj d)) ≫
          W.mapDerivedCategoryFactors.inv.app
            ((cochainDoubleFunctor B 0).obj (F.mapArrow.obj d)) := by
      rw [derivedTwoTermRestrictionIso_hom_eq, he]
      simp
    let I : W.mapArrow ⋙ D ≅ G ⋙ W.mapDerivedCategory :=
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (cochainDoubleFunctorMapComplexIso W 0) _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (cochainDoubleFunctor B 0)
        W.mapDerivedCategoryFactors.symm ≪≫ (Functor.associator _ _ _).symm
    have hI : I.hom.app (F.mapArrow.obj d) =
        (derivedTwoTermRestrictionIso W 0 e).hom := by
      rw [hhom]
      simp [I, Functor.comp_obj]
      exact Category.id_comp _
    have hdlc : I.hom.app (F.mapArrow.obj d) ≫
          W.mapDerivedCategory.map (DerivedCategory.Q.map
            ((cochainDoubleFunctorMapComplexIso F 0).hom.app d ≫ Fc.map i)) ≫
          W.mapDerivedCategoryFactors.hom.app (Fc.obj L) =
        DerivedCategory.Q.map
          ((cochainDoubleFunctorMapComplexIso (F ⋙ W) 0).hom.app d ≫
            ((F ⋙ W).mapHomologicalComplex (ComplexShape.up ℤ)).map i) :=
      HodgeAtoms.Stack.doubleLowerComparison F W d i
    calc ((ψ ≫ (derivedTwoTermRestrictionIso W 0 e).hom) ≫
          W.mapDerivedCategory.map (DerivedCategory.Q.map
            ((cochainDoubleFunctorMapComplexIso F 0).hom.app d ≫ Fc.map i))) ≫
          W.mapDerivedCategoryFactors.hom.app (Fc.obj L)
        = ψ ≫ (((derivedTwoTermRestrictionIso W 0 e).hom ≫
            W.mapDerivedCategory.map (DerivedCategory.Q.map
              ((cochainDoubleFunctorMapComplexIso F 0).hom.app d ≫ Fc.map i))) ≫
            W.mapDerivedCategoryFactors.hom.app (Fc.obj L)) := by
          simp only [Category.assoc]
      _ = ψ ≫ ((I.hom.app (F.mapArrow.obj d) ≫
            W.mapDerivedCategory.map (DerivedCategory.Q.map
              ((cochainDoubleFunctorMapComplexIso F 0).hom.app d ≫ Fc.map i))) ≫
            W.mapDerivedCategoryFactors.hom.app (Fc.obj L)) := by
          rw [← hI]
      _ = ψ ≫ (I.hom.app (F.mapArrow.obj d) ≫
            W.mapDerivedCategory.map (DerivedCategory.Q.map
              ((cochainDoubleFunctorMapComplexIso F 0).hom.app d ≫ Fc.map i)) ≫
            W.mapDerivedCategoryFactors.hom.app (Fc.obj L)) := by
          simp only [Category.assoc]
      _ = ψ ≫ DerivedCategory.Q.map
            ((cochainDoubleFunctorMapComplexIso (F ⋙ W) 0).hom.app d ≫
              ((F ⋙ W).mapHomologicalComplex (ComplexShape.up ℤ)).map i) := by
          rw [hdlc]
      _ = η ≫ DerivedCategory.Q.map (Hc.map π) := hψ
  exact hφside.trans hψside.symm

end HodgeAtoms.Stack.CotangentLocal
