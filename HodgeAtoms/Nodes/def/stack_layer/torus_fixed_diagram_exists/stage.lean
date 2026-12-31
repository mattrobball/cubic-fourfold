module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_public.TorusFixedDiagram
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.descent.api
import HodgeAtoms.Nodes.«def».stack_layer.point_evaluation_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.basic_setup

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

variable {S : Scheme.{u}} {T : Grp (Over S)}

/-- The strict diagram of coherent fixed categories for one reparametrization. -/
private noncomputable def stageFixedStrictFunctor {H : (Over S)ᵒᵖ ⥤ GrpCat.{u}}
    (ρ : H ⟶ yonedaGrp.obj T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val) :
    (Over S)ᵒᵖ ⥤ Cat.{u + 1, u + 1} where
  obj U := HomotopyFixedFiber ρ A U.unop
  map φ := (HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp _) A φ.unop).toCatHom
  map_id U :=
    congrArg Functor.toCatHom (HomotopyFixedFiber.restrict_id ρ A U.unop)
  map_comp φ ψ :=
    congrArg Functor.toCatHom
      (HomotopyFixedFiber.restrict_comp ρ (𝟙 H) ρ (Category.id_comp _) (𝟙 H) ρ
        (Category.id_comp _) A φ.unop ψ.unop).symm

/-- Hom-shrinking a groupoid keeps groupoid fibres. -/
private theorem shrinkHoms_isGroupoid {D : Type*} [Category D] [IsGroupoid D]
    [LocallySmall.{u} D] : IsGroupoid (ShrinkHoms D) := by
  refine ⟨fun {x y} f => ?_⟩
  refine ⟨⟨(ShrinkHoms.functor D).map
    (@CategoryTheory.inv _ _ _ _ ((ShrinkHoms.inverse D).map f) (IsGroupoid.all_isIso _)), ?_, ?_⟩⟩
  · apply (ShrinkHoms.inverse D).map_injective
    exact ((ShrinkHoms.inverse D).map_comp f _).trans
      ((congrArg₂ (· ≫ ·) rfl (Stack.shrinkHoms_inverse_map_functor_map _)).trans
        ((@IsIso.hom_inv_id _ _ _ _ ((ShrinkHoms.inverse D).map f)
          (IsGroupoid.all_isIso _)).trans ((ShrinkHoms.inverse D).map_id x).symm))
  · apply (ShrinkHoms.inverse D).map_injective
    exact ((ShrinkHoms.inverse D).map_comp _ f).trans
      ((congrArg₂ (· ≫ ·) (Stack.shrinkHoms_inverse_map_functor_map _) rfl).trans
        ((@IsIso.inv_hom_id _ _ _ _ ((ShrinkHoms.inverse D).map f)
          (IsGroupoid.all_isIso _)).trans ((ShrinkHoms.inverse D).map_id y).symm))

/-- The shrunk fixed pseudofunctor for one reparametrization, as a slice stack.
Groupoid fibres and the stack condition are filled in below. -/
private noncomputable def fixedSliceStack {H : (Over S)ᵒᵖ ⥤ GrpCat.{u}}
    (ρ : H ⟶ yonedaGrp.obj T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val) : FppfSliceStack S := by
  letI : ∀ b : LocallyDiscrete (Over S)ᵒᵖ,
      LocallySmall.{u} ((Stack.strictPseudofunctor (stageFixedStrictFunctor ρ X A)).obj b) :=
    fun b => @locallySmall_of_faithful _ _ _ _ (HomotopyFixedFiber.evaluate ρ A b.as.unop)
      (homotopyFixedFiber_evaluate_faithful ρ A X.property.1 b.as.unop) _
  exact ⟨Stack.Pseudofunctor.shrinkHoms (Stack.strictPseudofunctor (stageFixedStrictFunctor ρ X A)),
    ⟨fun U => by
      haveI : IsGroupoid (HomotopyFixedFiber ρ A U.unop) :=
        isGroupoid_homotopyFixedFiber ρ A X.property.1 U.unop
      haveI : LocallySmall.{u} A.action.Grothendieck := inferInstance
      haveI : LocallySmall.{u} (HomotopyFixedFiber ρ A U.unop) := by
        have h := locallySmall_fixedPseudofunctor_obj ρ A X.property.1 U.unop
        rwa [fixedPseudofunctor_obj] at h
      exact @shrinkHoms_isGroupoid (HomotopyFixedFiber ρ A U.unop) _ _ _, by
        haveI : X.val.IsStack (Scheme.fppfTopology.over S) := X.property.2
        have hQ : (Stack.strictPseudofunctor (stageFixedStrictFunctor ρ X A)).IsStack
            (Scheme.fppfTopology.over S) := by
          have hfun : stageFixedStrictFunctor ρ X A = fixedStrictFunctor ρ A := by
            have hU : ∀ U : (Over S)ᵒᵖ, (stageFixedStrictFunctor ρ X A).obj U =
                (fixedStrictFunctor ρ A).obj U :=
              fun U => (fixedStrictFunctor_obj ρ A U.unop).symm
            have cast_functor : ∀ {C₁ C₂ D₁ D₂ : Cat.{u + 1, u + 1}} (F : C₁ ⥤ C₂)
                (h₁ : C₁ = D₁) (h₂ : C₂ = D₂),
                cast (by rw [h₁, h₂]) F =
                  (eqToHom h₁.symm).toFunctor ⋙ F ⋙ (eqToHom h₂).toFunctor := by
              intro C₁ C₂ D₁ D₂ F h₁ h₂
              subst h₁; subst h₂
              simp only [eqToHom_refl, CategoryTheory.Cat.Hom.id_toFunctor, cast_eq,
                CategoryTheory.Functor.id_comp, CategoryTheory.Functor.comp_id]
            refine CategoryTheory.Functor.ext hU (fun {U V} φ => ?_)
            have hmap := fixedStrictFunctor_map_heq ρ A φ
            have htype : ((fixedStrictFunctor ρ A).obj U ⥤
                  (fixedStrictFunctor ρ A).obj V) =
                ((stageFixedStrictFunctor ρ X A).obj U ⥤
                  (stageFixedStrictFunctor ρ X A).obj V) := by
              rw [← hU U, ← hU V]
            have hmapEq : cast htype ((fixedStrictFunctor ρ A).map φ).toFunctor =
                HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp _) A φ.unop :=
              eq_of_heq ((cast_heq htype _).trans hmap)
            have hinj : ∀ {C D : Cat.{u + 1, u + 1}} {F G : C ⟶ D},
                F.toFunctor = G.toFunctor → F = G :=
              fun {C D F G} h => CategoryTheory.Cat.ext h
            refine hinj ?_
            show (HomotopyFixedFiber.restrict ρ (𝟙 H) ρ (Category.id_comp _) A φ.unop) =
              (eqToHom (hU U)).toFunctor ⋙ ((fixedStrictFunctor ρ A).map φ).toFunctor ⋙
                (eqToHom (hU V).symm).toFunctor
            rw [← hmapEq]
            exact cast_functor ((fixedStrictFunctor ρ A).map φ).toFunctor (hU U).symm (hU V).symm
          have h : (fixedPseudofunctor ρ A).IsStack (Scheme.fppfTopology.over S) :=
            isStack_fixedPseudofunctor ρ A X.property.1
          rw [fixedPseudofunctor_eq] at h
          rw [hfun]
          exact h
        exact Stack.SmoothAmbientConeQuotient.shrinkHoms_isStack_of_isStack
          (Scheme.fppfTopology.over S) _ hQ⟩⟩

universe v₁ v' w w' u'

variable {C : Type v₁} [Category.{w} C] (K : Cᵒᵖ ⥤ Cat.{w', v'})

/-- The unit coherence of a hom-shrunk strict diagram is the identity transport. -/
private theorem shrinkStrict_mapId_hom
    [∀ b, LocallySmall.{u'} ((Stack.strictPseudofunctor K).obj b)] (a : LocallyDiscrete Cᵒᵖ) :
    ∃ h, (((Stack.Pseudofunctor.shrinkHoms.{u'} (Stack.strictPseudofunctor K)).mapId a).hom =
      eqToHom h) := by
  have hfun : (𝟙 ((Stack.Pseudofunctor.shrinkHoms.{u'} (Stack.strictPseudofunctor K)).obj a)) =
      (Stack.Pseudofunctor.shrinkHoms.{u'} (Stack.strictPseudofunctor K)).map (𝟙 a) := by
    apply congrArg Functor.toCatHom
    show (𝟭 _) = (ShrinkHoms.inverse _ ⋙
      ((Stack.strictPseudofunctor K).map (𝟙 a)).toFunctor ⋙ ShrinkHoms.functor _)
    have h_id : (Stack.strictPseudofunctor K).map (𝟙 a) = 𝟙 _ :=
      Stack.strictPseudofunctor_map_id K a.as
    rw [h_id]
    refine CategoryTheory.Functor.hext (fun Y => rfl) (fun Y Z φ => ?_)
    have key : (ShrinkHoms.functor _).map ((ShrinkHoms.inverse _).map φ) = φ :=
      (ShrinkHoms.functor_map _ ((ShrinkHoms.inverse _).map φ)).trans
        (Equiv.apply_symm_apply _ φ)
    exact heq_of_eq key.symm
  refine ⟨hfun.symm, ?_⟩
  apply Cat.Hom₂.ext
  ext Y
  have hh : ∀ Z, ((Cat.Hom.toNatIso ((Stack.strictPseudofunctor K).mapId a)).app Z).hom =
      eqToHom _ :=
    fun Z => Stack.PointEvaluation.comp_eq_of_iso _ _
      (Stack.strictPseudofunctor_mapId_inv_app K a.as Z)
  have hL : ((Stack.Pseudofunctor.shrinkHoms.{u'} (Stack.strictPseudofunctor K)).mapId a).hom.toNatTrans.app Y =
      (ShrinkHoms.functor _).map
        (((Cat.Hom.toNatIso ((Stack.strictPseudofunctor K).mapId a)).app Y).hom) := rfl
  have hR : (eqToHom hfun.symm).toNatTrans.app Y = eqToHom _ := Cat.eqToHom_app _ _ _ _
  have hhY : ((Cat.Hom.toNatIso ((Stack.strictPseudofunctor K).mapId a)).app Y).hom =
      eqToHom _ := hh Y
  rw [hL, hR, hhY, eqToHom_map]
  rfl

/-- The composition coherence of a hom-shrunk strict diagram is the identity transport. -/
private theorem shrinkStrict_mapComp_hom
    [∀ b, LocallySmall.{u'} ((Stack.strictPseudofunctor K).obj b)]
    {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) :
    ∃ h, (((Stack.Pseudofunctor.shrinkHoms.{u'} (Stack.strictPseudofunctor K)).mapComp f g).hom =
      eqToHom h) := by
  have hfun : (Stack.Pseudofunctor.shrinkHoms.{u'} (Stack.strictPseudofunctor K)).map (f ≫ g) =
      (Stack.Pseudofunctor.shrinkHoms.{u'} (Stack.strictPseudofunctor K)).map f ≫
        (Stack.Pseudofunctor.shrinkHoms.{u'} (Stack.strictPseudofunctor K)).map g := by
    apply congrArg Functor.toCatHom
    show (ShrinkHoms.inverse _ ⋙
        ((Stack.strictPseudofunctor K).map (f ≫ g)).toFunctor ⋙
          ShrinkHoms.functor _) =
      (ShrinkHoms.inverse _ ⋙ ((Stack.strictPseudofunctor K).map f).toFunctor ⋙
        ShrinkHoms.functor _) ⋙
        (ShrinkHoms.inverse _ ⋙ ((Stack.strictPseudofunctor K).map g).toFunctor ⋙
          ShrinkHoms.functor _)
    have h_comp : (Stack.strictPseudofunctor K).map (f ≫ g) =
        (Stack.strictPseudofunctor K).map f ≫ (Stack.strictPseudofunctor K).map g :=
      Stack.strictPseudofunctor_map_comp K f.as g.as
    rw [h_comp]
    refine CategoryTheory.Functor.hext (fun Y => rfl) (fun Y Z φ => ?_)
    have key : (ShrinkHoms.functor _).map
        (((Stack.strictPseudofunctor K).map g).toFunctor.map
          (((Stack.strictPseudofunctor K).map f).toFunctor.map ((ShrinkHoms.inverse _).map φ))) =
      (ShrinkHoms.functor _).map (((Stack.strictPseudofunctor K).map g).toFunctor.map
        ((ShrinkHoms.inverse _).map ((ShrinkHoms.functor _).map
          (((Stack.strictPseudofunctor K).map f).toFunctor.map
            ((ShrinkHoms.inverse _).map φ))))) := by
      rw [Stack.shrinkHoms_inverse_map_functor_map]
      rfl
    exact heq_of_eq key
  refine ⟨hfun, ?_⟩
  apply Cat.Hom₂.ext
  ext Y
  have hh : ∀ Z, ((Cat.Hom.toNatIso ((Stack.strictPseudofunctor K).mapComp f g)).app Z).hom =
      eqToHom _ :=
    fun Z => Stack.PointEvaluation.comp_eq_of_iso _ _
      (Stack.strictPseudofunctor_mapComp_inv_app K f.as g.as Z)
  have hL : ((Stack.Pseudofunctor.shrinkHoms.{u'} (Stack.strictPseudofunctor K)).mapComp f g).hom.toNatTrans.app Y =
      (ShrinkHoms.functor _).map
        (((Cat.Hom.toNatIso ((Stack.strictPseudofunctor K).mapComp f g)).app Y).hom) := rfl
  have hR : (eqToHom hfun).toNatTrans.app Y = eqToHom _ := Cat.eqToHom_app _ _ _ _
  have hhY : ((Cat.Hom.toNatIso ((Stack.strictPseudofunctor K).mapComp f g)).app Y).hom =
      eqToHom _ := hh Y
  rw [hL, hR, hhY, eqToHom_map]
  rfl

/-- The homotopy fixed points of each reparametrization form a groupoid stack whose fibres are
the shrunk fixed categories and whose restriction maps are restriction of fixed objects. -/
@[blueprint "torus_fixed_stage_exists"]
theorem torusFixedStage_exists (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val) :
    ∃ Y : TorusReparametrizations T → FppfSliceStack S,
    ∃ _ : ∀ (i : TorusReparametrizations T) (U : Over S),
      (Y i).val.obj ⟨op U⟩ = torusFixedFiberCat X A i U,
    (∀ (i : TorusReparametrizations T) {V U : Over S} (f : V ⟶ U),
      letI : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A U)
      letI : (HomotopyFixedFiber.evaluate i.overTarget A V).Faithful :=
        homotopyFixedFiber_evaluate_faithful _ A X.property.1 V
      letI : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A V) :=
        locallySmall_of_faithful (HomotopyFixedFiber.evaluate _ A V)
      HEq ((Y i).val.map ⟨f.op⟩)
        (((ShrinkHoms.equivalence _).inverse ⋙
          HomotopyFixedFiber.restrict i.overTarget (𝟙 _) i.overTarget
            (Category.id_comp _) A f ⋙ (ShrinkHoms.equivalence _).functor).toCatHom)) ∧
    (∀ (i : TorusReparametrizations T) (U : Over S),
      ∃ h, ((Y i).val.mapId ⟨op U⟩).hom = eqToHom h) ∧
    (∀ (i : TorusReparametrizations T) {W V U : Over S}
      (f : V ⟶ U) (g : W ⟶ V),
      ∃ h, ((Y i).val.mapComp ⟨f.op⟩ ⟨g.op⟩).hom = eqToHom h) := by
  refine ⟨fun i => fixedSliceStack i.overTarget X A, fun i U => rfl, ?_, ?_, ?_⟩
  · intro i V U f
    exact HEq.rfl
  · intro i U
    haveI : ∀ b : LocallyDiscrete (Over S)ᵒᵖ,
        LocallySmall.{u} ((Stack.strictPseudofunctor (stageFixedStrictFunctor i.overTarget X A)).obj b) :=
      fun b => @locallySmall_of_faithful _ _ _ _ (HomotopyFixedFiber.evaluate i.overTarget A b.as.unop)
        (homotopyFixedFiber_evaluate_faithful i.overTarget A X.property.1 b.as.unop) _
    exact shrinkStrict_mapId_hom (stageFixedStrictFunctor i.overTarget X A) ⟨op U⟩
  · intro i W V U f g
    haveI : ∀ b : LocallyDiscrete (Over S)ᵒᵖ,
        LocallySmall.{u} ((Stack.strictPseudofunctor (stageFixedStrictFunctor i.overTarget X A)).obj b) :=
      fun b => @locallySmall_of_faithful _ _ _ _ (HomotopyFixedFiber.evaluate i.overTarget A b.as.unop)
        (homotopyFixedFiber_evaluate_faithful i.overTarget A X.property.1 b.as.unop) _
    exact shrinkStrict_mapComp_hom (stageFixedStrictFunctor i.overTarget X A) ⟨f.op⟩ ⟨g.op⟩

end HodgeAtoms
