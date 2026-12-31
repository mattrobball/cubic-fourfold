module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_conormal_homology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentConormalCycleValue.api
public import StacksFrontier.Cotangent.SheavesOfRings.BaseChangedNaiveMapConormal
public import StacksFrontier.CategoryTheory.Sites.Modules.NaiveCotangentOfSurjection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators

public section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)

open Simplicial Stacks.CategoryTheory.Sheaf

open Stacks.Sites.Conormal

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison sends the distinguished cycle for a kernel section
to the class of the corresponding constant relation, with positive sign. -/
theorem cotangentComplexComparison_conormalCycle :
    let c := (cotangentComplexComparison_with_faces φ).choose_spec.choose_spec.choose;
      ∀ (V : C) (a : A.obj.obj (op V)) (ha : φ.hom.app (op V) a = 0),
        (c.hom.f (-1) ≫ (canonicalNaiveComparison.{w,w,w} τ φ).f (-1)).val.app (op V)
          (cotangentConormalCycleValue φ V a) =
        naiveConormalClass.{w,w,w} τ φ (op V) (coefficientRelation τ φ (op V) a ha) := by
  intro c
  let q := (cotangentComplexComparison_with_faces φ).choose_spec.choose
  obtain ⟨_, hb, hf, he⟩ := (cotangentComplexComparison_with_faces φ).choose_spec.choose_spec.choose_spec
  intro V a ha
  let U := op V
  let X (t : A.obj.obj U) :
      ((presheafCotangentAugmentedStages φ.hom).obj (op ⦋1⦌)).left.right.obj U :=
    MvPolynomial.X (MvPolynomial.C t)
  let x (t : A.obj.obj U) := (q 1).app U (X t)
  have hface (i : Fin 2) (t : A.obj.obj U) : faceSections τ φ i U (x t) =
      (q 0).app U (((presheafCotangentAugmentedStages φ.hom).map
        (SimplexCategory.δ i).op).left.right.app U (X t)) :=
    congrArg (fun k => k.app U (X t)) (hf 0 i).symm
  have h₀ (t : A.obj.obj U) : faceSections τ φ 0 U (x t) =
      (resolutionBase τ φ (op ⦋0⦌)).hom.app U t := by
    refine (hface 0 t).trans ?_
    exact (congrArg (fun p => (q 0).app U p)
      (presheafCotangentAugmentedStages_δ_zero_X φ.hom U (MvPolynomial.C t))).trans
        (congrArg (fun k => k.app U t) (hb 0))
  have h₁ (t : A.obj.obj U) : faceSections τ φ 1 U (x t) =
      (q 0).app U (MvPolynomial.X (φ.hom.app U t)) := by
    refine (hface 1 t).trans ?_
    have ht : ((presheafCotangentAugmentedStages φ.hom).obj (op ⦋0⦌)).hom.right.app U
        (MvPolynomial.C t) = φ.hom.app U t :=
      congrArg (fun k : A.obj ⟶ B.obj => k.app U t)
        (Under.w ((presheafCotangentAugmentedStages φ.hom).obj (op ⦋0⦌)).hom)
    exact congrArg (fun p => (q 0).app U p)
      ((presheafCotangentAugmentedStages_δ_one_X φ.hom U (MvPolynomial.C t)).trans
        (congrArg MvPolynomial.X ht))
  have hfaceDiff : faceDifference τ φ U (x a - x 0) = baseRelation τ φ U a ha := by
    apply Subtype.ext
    rw [faceDifference_coe]
    change faceSections τ φ 0 U (x a - x 0) - faceSections τ φ 1 U (x a - x 0) =
      (resolutionBase τ φ (op ⦋0⦌)).hom.app U a
    have hsub (i : Fin 2) : faceSections τ φ i U (x a - x 0) =
        faceSections τ φ i U (x a) - faceSections τ φ i U (x 0) :=
      map_sub (((standardResolution τ φ).left.δ i).right.hom.app U).hom _ _
    rw [hsub, hsub, h₀, h₀, h₁, h₁, ha, map_zero, map_zero, sub_self, sub_zero, sub_zero]
  let K := cotangentCochainComplexOfSheafMap φ
  let e := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
    (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv
  let d := cotangentComplex_degreeIso τ φ 1
  let D := (cotangentSimplicialModule τ φ).universalDerivation (op ⦋1⦌)
  have hh : (c.hom.f (-1) ≫ d.hom).val.app U (cotangentConormalCycleValue φ V a) =
      D.d (x a - x 0) := by
    rw [cotangentConormalCycleValue_eq]
    change (e ≫ c.hom.f (-1) ≫ d.hom).val.app U
      (cotangentSheafGenerator φ 1 V (X a) - cotangentSheafGenerator φ 1 V (X 0)) = _
    rw [map_sub, map_sub]
    exact congrArg₂ (fun x y => x - y) (he 1 V (X a)) (he 1 V (X 0))
  let f := (canonicalNaiveComparison.{w,w,w} τ φ).f (-1)
  have h : c.hom.f (-1) ≫ f = (c.hom.f (-1) ≫ d.hom) ≫ d.inv ≫ f := by simp
  rw [h]
  change f.val.app U (d.inv.val.app U ((c.hom.f (-1) ≫ d.hom).val.app U
    (cotangentConormalCycleValue φ V a))) = _
  rw [hh, canonicalNaiveComparison_negOne_apply, hfaceDiff, canonicalNaiveClass_eq]
  rfl

end HodgeAtoms.Stack
