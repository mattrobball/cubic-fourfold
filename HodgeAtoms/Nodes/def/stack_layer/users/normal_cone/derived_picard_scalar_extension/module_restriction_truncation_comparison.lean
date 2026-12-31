module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.good_truncation_map_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_slices
import StacksFrontier.Algebra.Homology.StrictlyPerfectRestrictionOfLE
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SliceRestrictionColimits

public section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

section ScalarData

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [hA : Abelian (Sheaf J AddCommGrpCat.{w})]
  [hDerA : HasDerivedCategory (Sheaf J AddCommGrpCat.{w})]
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  (O : Sheaf J RingCat.{w}) [hM : Abelian (SheafOfModules.{w} O)]
  [hDerM : HasDerivedCategory (SheafOfModules.{w} O)]

set_option quotPrecheck false in
local notation "CategoryTheory.Functor.mapHomologicalComplex(" F ", " hF ")" =>
  (show CochainComplex _ ℤ ⥤ CochainComplex _ ℤ from
    (letI : (F).PreservesZeroMorphisms := hF
     CategoryTheory.Functor.mapHomologicalComplex (F) (.up ℤ)))

local notation "W" => SheafOfModules.toSheaf O

section Slice

variable (U : C)
  [hU : Abelian (Sheaf (J.over U) AddCommGrpCat.{w})]
  [hDerU : HasDerivedCategory (Sheaf (J.over U) AddCommGrpCat.{w})]
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
  [hMU : Abelian (SheafOfModules.{w} (O.over U))]
  [hDerMU : HasDerivedCategory (SheafOfModules.{w} (O.over U))]

include hA hDerA hDerM hU hDerU hDerMU in
/-- The truncation comparison after forgetting scalars and the module
truncation comparison agree on sections. -/
@[blueprint "module_restriction_truncation_comparison"]
theorem moduleRestrictionTruncationComparison :
    letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
    letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
    letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
    letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
    ∀ (hR : @Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive)
        (@Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive)
        (SheafOfModules.overFunctor O U)),
      ∃ (truncation : (((letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
            @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive;
          goodTruncationArrow (SheafOfModules.{w} O)) ⋙ (W).mapArrow) ⋙
            (J.overPullback AddCommGrpCat.{w} U).mapArrow ≅
          CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
            ((letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
              @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive;
              goodTruncationArrow (SheafOfModules.{w} (O.over U))) ⋙
              (SheafOfModules.toSheaf (O.over U)).mapArrow)))
        (truncationMod : (((letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
              @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
            goodTruncationArrow (SheafOfModules.{w} O)) ⋙
              (SheafOfModules.overFunctor O U).mapArrow) ≅
          CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR) ⋙
            ((letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
              @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive
              goodTruncationArrow (SheafOfModules.{w} (O.over U)))))),
        ∀ (K : @CochainComplex (SheafOfModules.{w} O) _
            (@Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive) ℤ _ _)
          (V : Over U),
          let dK := (letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
              @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
            goodTruncationArrow (SheafOfModules.{w} O)).obj K
          let dKU := (letI : HasZeroMorphisms (SheafOfModules.{w} (O.over U)) :=
              @Preadditive.preadditiveHasZeroMorphisms _ _ hMU.toPreadditive
            goodTruncationArrow (SheafOfModules.{w} (O.over U))).obj
              ((CategoryTheory.Functor.mapHomologicalComplex((SheafOfModules.overFunctor O U), hR)).obj K)
          (∀ m : dK.left.val.obj (op V.left),
            ((truncation.hom.app K).left.hom.app (op V)).hom m =
              (show dKU.left.val.obj (op V) from
                ((truncationMod.hom.app K).left.val.app (op V) m))) ∧
          (∀ m : dK.right.val.obj (op V.left),
            ((truncation.hom.app K).right.hom.app (op V)).hom m =
              (show dKU.right.val.obj (op V) from
                ((truncationMod.hom.app K).right.val.app (op V) m))) := by
  intro hR
  letI : Preadditive (SheafOfModules.{w} O) := hM.toPreadditive
  letI : Preadditive (SheafOfModules.{w} (O.over U)) := hMU.toPreadditive
  letI : HasZeroMorphisms (Sheaf (J.over U) AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hU.toPreadditive
  letI : HasZeroMorphisms (Sheaf J AddCommGrpCat.{w}) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hA.toPreadditive
  letI : (SheafOfModules.overFunctor O U).PreservesZeroMorphisms := hR
  have hLim : PreservesFiniteLimits (SheafOfModules.overFunctor O U) :=
    inferInstanceAs (PreservesFiniteLimits
      (SheafOfModules.pushforward (𝟙 (O.over U))))
  have hColim : PreservesFiniteColimits (SheafOfModules.overFunctor O U) := by
    haveI : HasSheafify (J.over U) AddCommGrpCat.{w} :=
      (abelianSheafification_of_slices (J.over U)).1
    haveI : (J.over U).WEqualsLocallyBijective AddCommGrpCat.{w} :=
      (abelianSheafification_of_slices (J.over U)).2
    haveI : HasSheafify J AddCommGrpCat.{w} := (abelianSheafification_of_slices J).1
    haveI : J.WEqualsLocallyBijective AddCommGrpCat.{w} :=
      (abelianSheafification_of_slices J).2
    haveI := Stacks.SheafOfModules.pushforward_preservesColimits (Over.forget U)
      (𝟙 (O.over U))
    exact Limits.PreservesColimitsOfSize.preservesFiniteColimits
      (SheafOfModules.pushforward (𝟙 (O.over U)))
  letI : PreservesFiniteLimits (SheafOfModules.overFunctor O U) := hLim
  letI : PreservesFiniteColimits (SheafOfModules.overFunctor O U) := hColim
  -- The module-level truncation comparison.
  let α : goodTruncationArrow (SheafOfModules.{w} O) ⋙
        (SheafOfModules.overFunctor O U).mapArrow ≅
      (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙
        goodTruncationArrow (SheafOfModules.{w} (O.over U)) :=
    goodTruncationNatIso (SheafOfModules.overFunctor O U)
  -- Forgetting scalars after module restriction is restriction after forgetting.
  let E : (SheafOfModules.overFunctor O U ⋙ SheafOfModules.toSheaf (O.over U)) ≅
      (SheafOfModules.toSheaf O ⋙ J.overPullback AddCommGrpCat.{w} U) :=
    NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by cat_disch)
  have hEinv : ∀ M : SheafOfModules.{w} O, E.inv.app M = 𝟙 _ := fun M => rfl
  -- The same comparison at the level of arrows.
  let eArr : (SheafOfModules.overFunctor O U).mapArrow ⋙
        (SheafOfModules.toSheaf (O.over U)).mapArrow ≅
      (SheafOfModules.toSheaf O).mapArrow ⋙
        (J.overPullback AddCommGrpCat.{w} U).mapArrow :=
    NatIso.ofComponents
      (fun A => Arrow.isoMk (E.app A.left) (E.app A.right) (E.hom.naturality A.hom))
      (by
        intro A B f
        apply Arrow.hom_ext <;> exact E.hom.naturality _)
  have heArr_inv_left : ∀ A : Arrow (SheafOfModules.{w} O),
      (eArr.inv.app A).left = E.inv.app A.left := fun A => rfl
  have heArr_inv_right : ∀ A : Arrow (SheafOfModules.{w} O),
      (eArr.inv.app A).right = E.inv.app A.right := fun A => rfl
  -- The additive truncation comparison: whisker α by forgetting scalars on the
  -- slice, reindexed along E.
  set β : ((goodTruncationArrow (SheafOfModules.{w} O) ⋙
          (SheafOfModules.toSheaf O).mapArrow) ⋙
          (J.overPullback AddCommGrpCat.{w} U).mapArrow) ≅
        (SheafOfModules.overFunctor O U).mapHomologicalComplex (.up ℤ) ⋙
          ((goodTruncationArrow (SheafOfModules.{w} (O.over U))) ⋙
            (SheafOfModules.toSheaf (O.over U)).mapArrow) :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ eArr.symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight α (SheafOfModules.toSheaf (O.over U)).mapArrow ≪≫
      Functor.associator _ _ _ with hβdef
  have hβleft : ∀ K : CochainComplex (SheafOfModules.{w} O) ℤ,
      (β.hom.app K).left =
        E.inv.app ((goodTruncationArrow (SheafOfModules.{w} O)).obj K).left ≫
          (SheafOfModules.toSheaf (O.over U)).map (α.hom.app K).left := by
    intro K
    simp [hβdef, heArr_inv_left]
  have hβright : ∀ K : CochainComplex (SheafOfModules.{w} O) ℤ,
      (β.hom.app K).right =
        E.inv.app ((goodTruncationArrow (SheafOfModules.{w} O)).obj K).right ≫
          (SheafOfModules.toSheaf (O.over U)).map (α.hom.app K).right := by
    intro K
    simp [hβdef, heArr_inv_right]
  have hcomp : ∀ {X Y Z : Sheaf (J.over U) AddCommGrpCat.{w}} (f : X ⟶ Y) (g : Y ⟶ Z)
      (V : Over U) (m : X.obj.obj (op V)),
      ((f ≫ g).hom.app (op V)).hom m = (g.hom.app (op V)).hom ((f.hom.app (op V)).hom m) :=
    fun f g V m => rfl
  have hEsec : ∀ (M : SheafOfModules.{w} O) (V : Over U) (m : M.val.obj (op V.left)),
      ((E.inv.app M).hom.app (op V)).hom m = m := fun M V m => rfl
  have hWU : ∀ {M N : SheafOfModules.{w} (O.over U)} (f : M ⟶ N) (V : Over U)
      (m : M.val.obj (op V)),
      (((SheafOfModules.toSheaf (O.over U)).map f).hom.app (op V)).hom m =
        (f.val.app (op V)) m := fun f V m => rfl
  refine ⟨β, α, fun K V => ⟨fun m => ?_, fun m => ?_⟩⟩
  · rw [hβleft K]
    exact (hcomp (E.inv.app _) ((SheafOfModules.toSheaf (O.over U)).map
        (α.hom.app K).left) V m).trans
      ((congrArg (fun y => (((SheafOfModules.toSheaf (O.over U)).map
          (α.hom.app K).left).hom.app (op V)).hom y) (hEsec _ V m)).trans
        (hWU (α.hom.app K).left V m))
  · rw [hβright K]
    exact (hcomp (E.inv.app _) ((SheafOfModules.toSheaf (O.over U)).map
        (α.hom.app K).right) V m).trans
      ((congrArg (fun y => (((SheafOfModules.toSheaf (O.over U)).map
          (α.hom.app K).right).hom.app (op V)).hom y) (hEsec _ V m)).trans
        (hWU (α.hom.app K).right V m))

end Slice

end ScalarData

end HodgeAtoms.Stack
