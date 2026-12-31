module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_direct_image_identification
public import Mathlib.CategoryTheory.Sites.Continuous

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.Sheaf

universe w

/-- If direct image of sheaves of sets is precomposition by a continuous functor,
the same holds for the transported direct image of commutative ring sheaves.
The isomorphism on underlying sheaves is the canonical direct image identification. -/
@[blueprint "ringed_direct_image_precomposition"]
theorem ringedDirectImage_precomposition
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K]
    (g : GeometricMorphism J K) (hg : g.R = F.sheafPushforwardContinuous (Type w) J K) :
    letI : @BraidedCategory (Sheaf J (Type w))
        _ toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    letI : @BraidedCategory (Sheaf K (Type w))
        _ toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let UJ := (sheafCommRingEquivCommRingObj J).functor ⋙
      CommRingObjCat.forget (Sheaf J (Type w))
    ∃ e : F.sheafPushforwardContinuous CommRingCat.{w} J K ≅ ringedDirectImage g,
      ∀ A : Sheaf K CommRingCat.{w},
        UJ.map (e.hom.app A) =
          eqToHom (congrArg (fun R => R.obj
            ((sheafCommRingEquivCommRingObj K).functor.obj A).X) hg.symm) ≫
          (RingedToposMorphism.underlyingDirectImageIdentification g).hom.app A := by
  intro UJ
  obtain ⟨L, R, adj⟩ := g
  dsimp only at hg
  subst hg
  let g : GeometricMorphism J K := ⟨L, F.sheafPushforwardContinuous (Type w) J K, adj⟩
  change ∃ e : F.sheafPushforwardContinuous CommRingCat.{w} J K ≅ ringedDirectImage g,
    ∀ A : Sheaf K CommRingCat.{w}, UJ.map (e.hom.app A) =
      𝟙 _ ≫ (RingedToposMorphism.underlyingDirectImageIdentification g).hom.app A
  let _ : MonoidalCategory (Sheaf J (Type w)) :=
    toSemiCartesianMonoidalCategory.toMonoidalCategory
  let _ : MonoidalCategory (Sheaf K (Type w)) :=
    toSemiCartesianMonoidalCategory.toMonoidalCategory
  let _ : @BraidedCategory (Sheaf J (Type w)) _
      toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let _ : @BraidedCategory (Sheaf K (Type w)) _
      toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let _ : Limits.PreservesLimitsOfSize.{0, 0} g.R := g.adj.rightAdjoint_preservesLimits
  let _ : Limits.PreservesFiniteProducts g.R := inferInstance
  let _ : g.R.Braided := Functor.Braided.ofChosenFiniteProducts g.R
  have hμ : ∀ (X Y : Sheaf K (Type w)) (U : Cᵒᵖ)
      (x : X.obj.obj (F.op.obj U)) (y : Y.obj.obj (F.op.obj U)),
      (Functor.LaxMonoidal.μ g.R X Y).hom.app U (x, y) = (x, y) := by
    intro X Y U x y
    have h₁ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_fst g.R X Y)) U) (x, y)
    have h₂ := ConcreteCategory.congr_hom (CC := fun X ↦ X) (NatTrans.congr_app
      (congrArg InducedCategory.Hom.hom (Functor.Monoidal.μ_snd g.R X Y)) U) (x, y)
    exact Prod.ext h₁ h₂
  let c : ∀ A : Sheaf K CommRingCat.{w},
      (F.sheafPushforwardContinuous CommRingCat.{w} J K).obj A ≅
        (ringedDirectImage g).obj A := fun A =>
    ObjectProperty.isoMk _ (NatIso.ofComponents
      (fun U => RingEquiv.toCommRingCatIso
        (R := A.obj.obj (F.op.obj U))
        (S := ((ringedDirectImage g).obj A).obj.obj U)
        { Equiv.refl (A.obj.obj (F.op.obj U)) with
          map_mul' := fun x y => by
            let RA := (sheafCommRingEquivCommRingObj K).functor.obj A
            exact (congrArg (fun p => ConcreteCategory.hom
              ((MonObj.mul (X := RA.X)).hom.app (F.op.obj U)) p) (hμ RA.X RA.X U x y)).symm
          map_add' := fun x y => by
            let RA := (sheafCommRingEquivCommRingObj K).functor.obj A
            exact (congrArg (fun p => ConcreteCategory.hom
              ((AddMonObj.add (X := RA.X)).hom.app (F.op.obj U)) p) (hμ RA.X RA.X U x y)).symm })
      (by intros; ext; rfl))
  refine ⟨NatIso.ofComponents c ?_, fun A => ?_⟩
  · intro A B f
    ext U x
    rfl
  · ext U x
    rfl

end CategoryTheory.Sheaf
