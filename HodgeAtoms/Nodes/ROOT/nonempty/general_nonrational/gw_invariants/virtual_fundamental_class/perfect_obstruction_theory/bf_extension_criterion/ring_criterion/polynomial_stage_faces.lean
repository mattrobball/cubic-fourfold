module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_map_simplicial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators

/-!
# Faces and maps of the first polynomial stages, on variables

The polynomial resolution of a map of presheaves of rings `ψ : A ⟶ B` has degree zero stage
`A[B]` and degree one stage `A[A[B]]`. The formulas of this file say what the augmentations, the
faces and the map induced by a square of rings do to variables and constants.
-/

public section

open CategoryTheory Opposite HodgeAtoms

namespace HodgeAtoms.Stack.PolynomialStageFaces

universe w

variable {C : Type w} [SmallCategory C] {A B : Cᵒᵖ ⥤ CommRingCat.{w}} (ψ : A ⟶ B)

local notation "Poly" ψ:arg n:arg =>
  Functor.obj (presheafCotangentAugmentedStages ψ) (op (SimplexCategory.mk n))

/-- The degree zero augmentation sends a constant to its image. -/
theorem zero_hom_C (V : Cᵒᵖ) (t : A.obj V) :
    (Poly ψ 0).hom.right.app V (MvPolynomial.C t) = ψ.app V t :=
  congrArg (fun k : A ⟶ B => k.app V t) (Under.w (Poly ψ 0).hom)

/-- The degree zero augmentation sends the variable of `x` to `x`. -/
theorem zero_hom_X (V : Cᵒᵖ) (x : B.obj V) :
    (Poly ψ 0).hom.right.app V (MvPolynomial.X x) = x :=
  presheafCotangentAugmentedStages_zero_hom_X ψ V x

/-- The first face of the degree one stage evaluates the outer variables. -/
theorem δ_zero_X (V : Cᵒᵖ) (p : (Poly ψ 0).left.right.obj V) :
    ((presheafCotangentAugmentedStages ψ).map (SimplexCategory.δ (0 : Fin 2)).op).left.right.app V
      (MvPolynomial.X p) = p :=
  presheafCotangentAugmentedStages_δ_zero_X ψ V p

/-- The second face of the degree one stage applies the augmentation inside the variables. -/
theorem δ_one_X (V : Cᵒᵖ) (p : (Poly ψ 0).left.right.obj V) :
    ((presheafCotangentAugmentedStages ψ).map (SimplexCategory.δ (1 : Fin 2)).op).left.right.app V
      (MvPolynomial.X p) = MvPolynomial.X ((Poly ψ 0).hom.right.app V p) :=
  presheafCotangentAugmentedStages_δ_one_X ψ V p

/-- The degree one augmentation of a variable is the degree zero augmentation of its name. -/
theorem one_hom_X (V : Cᵒᵖ) (p : (Poly ψ 0).left.right.obj V) :
    (Poly ψ 1).hom.right.app V (MvPolynomial.X p) = (Poly ψ 0).hom.right.app V p := by
  have h := congrArg (fun k : (Poly ψ 1).left ⟶ Under.mk ψ => k.right.app V (MvPolynomial.X p))
    (Over.w ((presheafCotangentAugmentedStages ψ).map (SimplexCategory.δ (0 : Fin 2)).op))
  exact h.symm.trans (congrArg (fun q => (Poly ψ 0).hom.right.app V q) (δ_zero_X ψ V p))

/-- The first face of the degree two stage evaluates the outer variables. -/
theorem δ_two_zero_X (V : Cᵒᵖ) (p : (Poly ψ 1).left.right.obj V) :
    ((presheafCotangentAugmentedStages ψ).map (SimplexCategory.δ (0 : Fin 3)).op).left.right.app V
      (MvPolynomial.X p) = p := by
  have h1 : ((presheafCotangentAugmentedStages ψ).map (SimplexCategory.δ (0 : Fin 3)).op).left =
      ((PresheafPolynomial.resolution A).obj (Under.mk ψ)).left.δ 0 := rfl
  have h2 : ((PresheafPolynomial.resolution A).obj (Under.mk ψ)).left.δ (0 : Fin 3) =
      ((PolyG A).resolutionFace 2 0).app (Under.mk ψ) :=
    Comonad.simplicialResolution_δ _ _ _
  rw [h1, h2, Comonad.resolutionFace_zero_app]
  exact polyG_counit_X _ V p

/-- The later faces of the degree two stage apply the faces of the degree one stage inside the
variables. -/
theorem δ_two_succ_X (i : Fin 2) (V : Cᵒᵖ) (p : (Poly ψ 1).left.right.obj V) :
    ((presheafCotangentAugmentedStages ψ).map
        (SimplexCategory.δ (i.succ : Fin 3)).op).left.right.app V (MvPolynomial.X p) =
      MvPolynomial.X
        (((presheafCotangentAugmentedStages ψ).map
          (SimplexCategory.δ (i : Fin 2)).op).left.right.app V p) := by
  have h1 : ((presheafCotangentAugmentedStages ψ).map
      (SimplexCategory.δ (i.succ : Fin 3)).op).left =
      ((PresheafPolynomial.resolution A).obj (Under.mk ψ)).left.δ i.succ := rfl
  have h2 : ((PresheafPolynomial.resolution A).obj (Under.mk ψ)).left.δ (i.succ : Fin 3) =
      ((PolyG A).resolutionFace 2 i.succ).app (Under.mk ψ) :=
    Comonad.simplicialResolution_δ _ _ _
  have h3 : ((PolyG A).resolutionFace 2 i.succ).app (Under.mk ψ) =
      (PolyG A).map (((PolyG A).resolutionFace 1 i).app (Under.mk ψ)) :=
    Comonad.resolutionFace_succ_app (PolyG A) 1 i (Under.mk ψ)
  have h4 : ((presheafCotangentAugmentedStages ψ).map (SimplexCategory.δ (i : Fin 2)).op).left =
      ((PolyG A).resolutionFace 1 i).app (Under.mk ψ) :=
    Comonad.simplicialResolution_δ _ _ _
  rw [h1, h2, h3, h4]
  exact polyG_map_X _ V p

section Square

variable {D : Type w} [SmallCategory D] {A' B' : Dᵒᵖ ⥤ CommRingCat.{w}} (ψ' : A' ⟶ B')
  {V : C} {U : D} (α : A.obj (op V) →+* A'.obj (op U)) (β : B.obj (op V) →+* B'.obj (op U))

/-- The map of degree zero stages induced by a square of rings, on constants. -/
theorem stage_map_C (t : A.obj (op V)) :
    (PresheafPolynomial.stageEquiv ψ' (op U) 1).symm
      (TauCeti.PolynomialResolution.map
          (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (ψ.app (op V)).hom.toAlgebra)
          (C := @CommAlgCat.of (A'.obj (op U)) _ (B'.obj (op U)) _ (ψ'.app (op U)).hom.toAlgebra)
          α β 1
        (PresheafPolynomial.stageEquiv ψ (op V) 1 (MvPolynomial.C t))) =
      MvPolynomial.C (α t) := by
  refine (RingEquiv.symm_apply_eq _).2 ?_
  refine (congrArg (TauCeti.PolynomialResolution.map
          (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (ψ.app (op V)).hom.toAlgebra)
          (C := @CommAlgCat.of (A'.obj (op U)) _ (B'.obj (op U)) _ (ψ'.app (op U)).hom.toAlgebra)
          α β 1)
    (presheafPolynomialStageMapAuxC' ψ V 0 t)).trans ?_
  refine Eq.trans ?_ (presheafPolynomialStageMapAuxC' ψ' U 0 (α t)).symm
  simp [TauCeti.PolynomialResolution.map_stage_succ]

/-- The map of degree zero stages induced by a square of rings, on variables. -/
theorem stage_map_X (x : B.obj (op V)) :
    (PresheafPolynomial.stageEquiv ψ' (op U) 1).symm
      (TauCeti.PolynomialResolution.map
          (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (ψ.app (op V)).hom.toAlgebra)
          (C := @CommAlgCat.of (A'.obj (op U)) _ (B'.obj (op U)) _ (ψ'.app (op U)).hom.toAlgebra)
          α β 1
        (PresheafPolynomial.stageEquiv ψ (op V) 1 (MvPolynomial.X x))) =
      MvPolynomial.X (β x) := by
  refine (RingEquiv.symm_apply_eq _).2 ?_
  refine (congrArg (TauCeti.PolynomialResolution.map
          (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (ψ.app (op V)).hom.toAlgebra)
          (C := @CommAlgCat.of (A'.obj (op U)) _ (B'.obj (op U)) _ (ψ'.app (op U)).hom.toAlgebra)
          α β 1)
    (PresheafPolynomial.stageEquiv_one_X ψ (op V) x)).trans ?_
  refine Eq.trans ?_ (PresheafPolynomial.stageEquiv_one_X ψ' (op U) (β x)).symm
  simp [TauCeti.PolynomialResolution.map_stage_succ]

/-- The map of degree one stages induced by a square of rings, on variables. -/
theorem stage_map_succ_X (y : (Poly ψ 0).left.right.obj (op V)) :
    (PresheafPolynomial.stageEquiv ψ' (op U) 2).symm
      (TauCeti.PolynomialResolution.map
          (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (ψ.app (op V)).hom.toAlgebra)
          (C := @CommAlgCat.of (A'.obj (op U)) _ (B'.obj (op U)) _ (ψ'.app (op U)).hom.toAlgebra)
          α β 2
        (PresheafPolynomial.stageEquiv ψ (op V) 2 (MvPolynomial.X y))) =
      MvPolynomial.X ((PresheafPolynomial.stageEquiv ψ' (op U) 1).symm
        (TauCeti.PolynomialResolution.map
          (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (ψ.app (op V)).hom.toAlgebra)
          (C := @CommAlgCat.of (A'.obj (op U)) _ (B'.obj (op U)) _ (ψ'.app (op U)).hom.toAlgebra)
          α β 1 (PresheafPolynomial.stageEquiv ψ (op V) 1 y))) := by
  refine (RingEquiv.symm_apply_eq _).2 ?_
  refine (congrArg (TauCeti.PolynomialResolution.map
          (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (ψ.app (op V)).hom.toAlgebra)
          (C := @CommAlgCat.of (A'.obj (op U)) _ (B'.obj (op U)) _ (ψ'.app (op U)).hom.toAlgebra)
          α β 2)
    (PresheafPolynomial.stageEquiv_succ_X ψ (op V) 0 y)).trans ?_
  refine Eq.trans ?_ (PresheafPolynomial.stageEquiv_succ_X ψ' (op U) 0 _).symm
  refine Eq.trans ?_ (congrArg MvPolynomial.X (RingEquiv.apply_symm_apply _ _).symm)
  simp [TauCeti.PolynomialResolution.map_stage_succ]

end Square

end HodgeAtoms.Stack.PolynomialStageFaces
