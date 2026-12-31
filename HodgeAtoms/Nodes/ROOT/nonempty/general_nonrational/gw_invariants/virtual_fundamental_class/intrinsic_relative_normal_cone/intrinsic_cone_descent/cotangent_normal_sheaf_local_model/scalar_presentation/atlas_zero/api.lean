module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.scalar_presentation

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- An equivariant morphism preserves the zero section. -/
private theorem equivariant_obj_zero {U B : Scheme.{0}} {C Q : StackInGroupoids.{0}}
    {πC : StackInGroupoids.Hom C (schemeStack U)} {πQ : StackInGroupoids.Hom Q (schemeStack U)}
    {e : StackInGroupoids.Hom (schemeStack U) (schemeStack B)}
    {A : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack U) C πC e}
    {A' : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack U) Q πQ e}
    (E : HodgeAtoms.Cones.EquivariantMorphism A A') (T : Scheme.{0})
    (g : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩) :
    Nonempty ((A'.zeroSection.app ⟨op T⟩).toFunctor.obj g ≅
      (E.φ.app ⟨op T⟩).toFunctor.obj ((A.zeroSection.app ⟨op T⟩).toFunctor.obj g)) := by
  have h1 := (E.zeroMod.hom.as.app ⟨op T⟩).toNatTrans.app g
  have : IsIso h1 := by
    have : IsGroupoid (Q.toSchPseudofunctor.obj ⟨op T⟩) := Q.isGroupoid _
    exact IsGroupoid.all_isIso _
  exact ⟨(asIso h1).symm⟩

/-- On the cone, scaling by zero produces the point of the zero section, with linear form zero. -/
private theorem cone_zero_point {U B : Scheme.{0}} (ground : U ⟶ B) (M : QuasicoherentSheaf U)
    (A : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack U)
      (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left)
      (schemeStackMap ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.hom)
      (schemeStackMap ground))
    (T : Over U)
    (hs : ∀ c : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X,
      ∃ scaled : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X,
        (A.m T.left 0).obj ⟨⟨c.left⟩⟩ = ⟨⟨scaled.left⟩⟩ ∧
          relativeSpecSymmetricAlgebraPullbackHomEquiv M T scaled =
            relativeSpecSymmetricAlgebraPullbackHomEquiv M T c ≫
              Scheme.Modules.globalSectionsSmul _ (0 : Γ(T.left, ⊤))) :
    ∃ z₀ : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X,
      relativeSpecSymmetricAlgebraPullbackHomEquiv M T z₀ = 0 ∧
        (A.zeroSection.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩ = ⟨⟨z₀.left⟩⟩ := by
  let cone := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X
  let g : (schemeStack U).toSchPseudofunctor.obj ⟨op T.left⟩ := ⟨⟨T.hom⟩⟩
  let pt := (A.zeroSection.app ⟨op T.left⟩).toFunctor.obj g
  have hover : pt.down.as ≫ cone.hom = T.hom :=
    Discrete.eq_of_hom (((A.zeroSection_over.hom.as.app ⟨op T.left⟩).toNatTrans.app g))
  let z₀ : T ⟶ cone := Over.homMk pt.down.as hover
  obtain ⟨scaled, hScaled, hpt⟩ := hs z₀
  have h0 : (A.m T.left 0).obj pt ≅ pt := by
    refine (A.zeroIso T.left).app pt ≪≫
      (A.zeroSection.app ⟨op T.left⟩).toFunctor.mapIso (eqToIso ?_)
    exact congrArg (fun f => (⟨⟨f⟩⟩ : (schemeStack U).toSchPseudofunctor.obj ⟨op T.left⟩)) hover
  have hsc : scaled = z₀ := by
    apply Over.OverMorphism.ext
    exact Discrete.eq_of_hom ((eqToIso hScaled).symm ≪≫ h0).hom
  have hzero : Scheme.Modules.globalSectionsSmul (𝟙_ T.left.Modules) (0 : Γ(T.left, ⊤)) = 0 := by
    have := Scheme.Modules.globalSectionsSmul_add (𝟙_ T.left.Modules) (0 : Γ(T.left, ⊤)) 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  refine ⟨z₀, ?_, rfl⟩
  rw [hsc] at hpt
  exact hpt.trans (by rw [hzero, Limits.comp_zero])

/-- A scalar presentation has atlas points representing the zero section. -/
theorem normalChartScalarPresentation_atlas_zero {U B : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (source : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ground : U ⟶ B) {M G : QuasicoherentSheaf U}
    (hG : Scheme.Modules.isFiniteLocallyFree U G.obj) (d : M ⟶ G)
    (quotientAction : HodgeAtoms.Cones.PointedContractingA1Action
      (schemeStack U) (conormalTranslationQuotient d).X (conormalTranslationQuotient d).toBase
      (schemeStackMap ground))
    (quotientScale : conormalQuotientScalarModel d quotientAction)
    (atlas : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X.left).toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor)
    (atlasSection : ∀ (T : Over U) (c : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X),
      letI := conormalTranslationGrpObjAdapter G
      letI := conormalTranslationAction d
      let atlasT := (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨c.left⟩⟩
      T ⟶ ((conormalQuotientTotal d).obj ⟨T.left, atlasT⟩).fiber.E)
    (α : Bicategory.Equivalence (conormalTranslationQuotient d).X.toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{1, 0} π source))
    (h : normalChartScalarPresentation π source ground hG d quotientAction quotientScale atlas atlasSection α) :
    ∀ T : Over U, ∃ z₀ : T ⟶ ((relativeSpecSymmetricAlgebraAddGrp U).obj (op M)).X,
      relativeSpecSymmetricAlgebraPullbackHomEquiv M T z₀ = 0 ∧
        Nonempty ((quotientAction.zeroSection.app ⟨op T.left⟩).toFunctor.obj ⟨⟨T.hom⟩⟩ ≅
          (atlas.app ⟨op T.left⟩).toFunctor.obj ⟨⟨z₀.left⟩⟩) := by
  obtain ⟨coneAction, tangentAction, quotientAtlas, hAtlas, hscale, -⟩ := h
  intro T
  obtain ⟨z₀, hz₀, hpt⟩ := cone_zero_point ground M coneAction T (fun c => by
    obtain ⟨scaled, hScaled, hpt, -⟩ := hscale T 0 c
    exact ⟨scaled, hScaled, hpt⟩)
  refine ⟨z₀, hz₀, ?_⟩
  subst hAtlas
  rw [← hpt]
  exact equivariant_obj_zero quotientAtlas T.left _

end HodgeAtoms.Stack
