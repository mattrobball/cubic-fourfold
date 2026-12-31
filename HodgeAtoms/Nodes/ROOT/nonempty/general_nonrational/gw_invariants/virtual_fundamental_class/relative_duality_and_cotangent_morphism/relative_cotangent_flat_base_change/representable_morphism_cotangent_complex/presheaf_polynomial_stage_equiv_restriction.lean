module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv

public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w

/-- The presheaf stage identifications are natural in the site object: restriction
along a morphism of the site corresponds, under the stage identifications, to the
varying-base polynomial resolution map of the evaluated rings. -/
@[blueprint "presheaf_polynomial_stage_equiv_restriction"]
theorem presheafPolynomialStageEquiv_restriction {C : Type v} [Category.{w} C]
    {A B : Cᵒᵖ ⥤ CommRingCat.{u}} (φ : A ⟶ B) {U V : Cᵒᵖ} (g : U ⟶ V) (n : ℕ) :
    (TauCeti.PolynomialResolution.map
        (B := @CommAlgCat.of (A.obj U) _ (B.obj U) _ (φ.app U).hom.toAlgebra)
        (C := @CommAlgCat.of (A.obj V) _ (B.obj V) _ (φ.app V).hom.toAlgebra)
        (A.map g).hom (B.map g).hom n).comp
        (PresheafPolynomial.stageEquiv φ U n).toRingHom =
      (PresheafPolynomial.stageEquiv φ V n).toRingHom.comp
        (((match n with
          | 0 => ((PresheafPolynomial.resolution A).obj (Under.mk φ)).right
          | k + 1 => ((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.obj
              (op (SimplexCategory.mk k))).right.map g).hom) := by
  -- Successor stage identifications fix coefficients.
  have heC : ∀ (W : Cᵒᵖ) (n : ℕ) (a : ↥(A.obj W)),
      PresheafPolynomial.stageEquiv φ W (n + 1) (MvPolynomial.C a) =
        MvPolynomial.C a := by
    intro W n a
    induction n with
    | zero =>
      show (MvPolynomial.renameEquiv (A.obj W)
        (PresheafPolynomial.stageEquiv φ W 0).toEquiv).toRingEquiv (MvPolynomial.C a) = _
      simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply,
        MvPolynomial.rename_C]
    | succ n _ =>
      cases n with
      | zero =>
        show (MvPolynomial.renameEquiv (A.obj W)
          (PresheafPolynomial.stageEquiv φ W 1).toEquiv).toRingEquiv (MvPolynomial.C a) = _
        simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply,
          MvPolynomial.rename_C]
      | succ n =>
        show (MvPolynomial.renameEquiv (A.obj W)
          (PresheafPolynomial.stageEquiv φ W (n + 2)).toEquiv).toRingEquiv
          (MvPolynomial.C a) = _
        simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply,
          MvPolynomial.rename_C]
  -- Stage one sends variables to variables over stage zero.
  have heX1 : ∀ (W : Cᵒᵖ) (s : ↥(B.obj W)),
      PresheafPolynomial.stageEquiv φ W 1 (MvPolynomial.X s) =
        MvPolynomial.X (PresheafPolynomial.stageEquiv φ W 0 s) := by
    intro W s
    show (MvPolynomial.renameEquiv (A.obj W)
        (PresheafPolynomial.stageEquiv φ W 0).toEquiv).toRingEquiv (MvPolynomial.X s) = _
    simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply]
    erw [MvPolynomial.rename_X]
    rfl
  -- Higher successor stage identifications send variables to variables.
  have heX2 : ∀ (W : Cᵒᵖ) (n : ℕ)
      (s : ↥((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.obj
          (op (SimplexCategory.mk n))).right.obj W)),
      PresheafPolynomial.stageEquiv φ W (n + 2) (MvPolynomial.X s) =
        MvPolynomial.X (PresheafPolynomial.stageEquiv φ W (n + 1) s) := by
    intro W n s
    show (MvPolynomial.renameEquiv (A.obj W)
        (PresheafPolynomial.stageEquiv φ W (n + 1)).toEquiv).toRingEquiv
        (MvPolynomial.X s) = _
    simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply]
    erw [MvPolynomial.rename_X]
    rfl
  -- A successor presheaf stage restricts coefficients by `A.map g`.
  have hRestC : ∀ (k : ℕ) (a : ↥(A.obj U)),
      (((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.obj
          (op (SimplexCategory.mk k))).right.map g).hom) (MvPolynomial.C a) =
        MvPolynomial.C ((A.map g).hom a) := by
    intro k a
    show (MvPolynomial.map (A.map g).hom) (MvPolynomial.rename _
      (MvPolynomial.C a)) = _
    rw [MvPolynomial.rename_C, MvPolynomial.map_C]
  -- Stage one restricts variables by the augmentation restriction.
  have hRestX0 : ∀ (x : ↥(B.obj U)),
      (((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.obj
          (op (SimplexCategory.mk 0))).right.map g).hom) (MvPolynomial.X x) =
        MvPolynomial.X ((((match 0 with
          | 0 => ((PresheafPolynomial.resolution A).obj (Under.mk φ)).right
          | m + 1 => ((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.obj
              (op (SimplexCategory.mk m))).right.map g).hom) x) := by
    intro x
    show (MvPolynomial.map (A.map g).hom) (MvPolynomial.rename _
      (MvPolynomial.X x)) = _
    erw [MvPolynomial.rename_X, MvPolynomial.map_X]; rfl
  -- A higher successor presheaf stage restricts variables by the previous restriction.
  have hRestXs : ∀ (m : ℕ)
      (x : ↥((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.obj
          (op (SimplexCategory.mk m))).right.obj U)),
      (((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.obj
          (op (SimplexCategory.mk (m + 1)))).right.map g).hom) (MvPolynomial.X x) =
        MvPolynomial.X ((((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.obj
          (op (SimplexCategory.mk m))).right.map g).hom) x) := by
    intro m x
    show (MvPolynomial.map (A.map g).hom) (MvPolynomial.rename _
      (MvPolynomial.X x)) = _
    erw [MvPolynomial.rename_X, MvPolynomial.map_X]; rfl
  induction n with
  | zero =>
    rw [TauCeti.PolynomialResolution.map_stage_zero]
    rfl
  | succ n ih =>
    cases n with
    | zero =>
      apply MvPolynomial.ringHom_ext
      · intro a
        show (TauCeti.PolynomialResolution.map
            (B := @CommAlgCat.of (A.obj U) _ (B.obj U) _ (φ.app U).hom.toAlgebra)
            (C := @CommAlgCat.of (A.obj V) _ (B.obj V) _ (φ.app V).hom.toAlgebra)
            (A.map g).hom (B.map g).hom 1)
            (PresheafPolynomial.stageEquiv φ U 1 (MvPolynomial.C a)) =
          PresheafPolynomial.stageEquiv φ V 1
            (((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.obj
                (op (SimplexCategory.mk 0))).right.map g).hom (MvPolynomial.C a))
        erw [heC U 0 a, hRestC 0 a, heC V 0 ((A.map g).hom a)]
        simp [TauCeti.PolynomialResolution.map_stage_succ]
      · intro x
        show (TauCeti.PolynomialResolution.map
            (B := @CommAlgCat.of (A.obj U) _ (B.obj U) _ (φ.app U).hom.toAlgebra)
            (C := @CommAlgCat.of (A.obj V) _ (B.obj V) _ (φ.app V).hom.toAlgebra)
            (A.map g).hom (B.map g).hom 1)
            (PresheafPolynomial.stageEquiv φ U 1 (MvPolynomial.X x)) =
          PresheafPolynomial.stageEquiv φ V 1
            (((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.obj
                (op (SimplexCategory.mk 0))).right.map g).hom (MvPolynomial.X x))
        erw [heX1 U x, hRestX0 x, heX1 V _]
        have hih := congrArg (MvPolynomial.X (R := ↥(A.obj V)))
          (DFunLike.congr_fun ih x)
        erw [TauCeti.PolynomialResolution.map_stage_succ]
        show (MvPolynomial.map (A.map g).hom)
            ((MvPolynomial.rename (TauCeti.PolynomialResolution.map
                (B := @CommAlgCat.of (A.obj U) _ (B.obj U) _ (φ.app U).hom.toAlgebra)
                (C := @CommAlgCat.of (A.obj V) _ (B.obj V) _ (φ.app V).hom.toAlgebra)
                (A.map g).hom (B.map g).hom 0))
              (MvPolynomial.X (PresheafPolynomial.stageEquiv φ U 0 x))) = _
        erw [MvPolynomial.rename_X, MvPolynomial.map_X]
        exact hih
    | succ m =>
      apply MvPolynomial.ringHom_ext
      · intro a
        show (TauCeti.PolynomialResolution.map
            (B := @CommAlgCat.of (A.obj U) _ (B.obj U) _ (φ.app U).hom.toAlgebra)
            (C := @CommAlgCat.of (A.obj V) _ (B.obj V) _ (φ.app V).hom.toAlgebra)
            (A.map g).hom (B.map g).hom (m + 2))
            (PresheafPolynomial.stageEquiv φ U (m + 2) (MvPolynomial.C a)) =
          PresheafPolynomial.stageEquiv φ V (m + 2)
            (((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.obj
                (op (SimplexCategory.mk (m + 1)))).right.map g).hom (MvPolynomial.C a))
        erw [heC U (m + 1) a, hRestC (m + 1) a, heC V (m + 1) ((A.map g).hom a)]
        simp [TauCeti.PolynomialResolution.map_stage_succ]
      · intro x
        show (TauCeti.PolynomialResolution.map
            (B := @CommAlgCat.of (A.obj U) _ (B.obj U) _ (φ.app U).hom.toAlgebra)
            (C := @CommAlgCat.of (A.obj V) _ (B.obj V) _ (φ.app V).hom.toAlgebra)
            (A.map g).hom (B.map g).hom (m + 2))
            (PresheafPolynomial.stageEquiv φ U (m + 2) (MvPolynomial.X x)) =
          PresheafPolynomial.stageEquiv φ V (m + 2)
            (((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.obj
                (op (SimplexCategory.mk (m + 1)))).right.map g).hom (MvPolynomial.X x))
        erw [heX2 U m x, hRestXs m x, heX2 V m
          ((((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.obj
              (op (SimplexCategory.mk m))).right.map g).hom) x)]
        have hih := congrArg (MvPolynomial.X (R := ↥(A.obj V)))
          (DFunLike.congr_fun ih x)
        erw [TauCeti.PolynomialResolution.map_stage_succ]
        show (MvPolynomial.map (A.map g).hom)
            ((MvPolynomial.rename (TauCeti.PolynomialResolution.map
                (B := @CommAlgCat.of (A.obj U) _ (B.obj U) _ (φ.app U).hom.toAlgebra)
                (C := @CommAlgCat.of (A.obj V) _ (B.obj V) _ (φ.app V).hom.toAlgebra)
                (A.map g).hom (B.map g).hom (m + 1)))
              (MvPolynomial.X (PresheafPolynomial.stageEquiv φ U (m + 1) x))) = _
        erw [MvPolynomial.rename_X, MvPolynomial.map_X]
        exact hih

end HodgeAtoms.Stack
