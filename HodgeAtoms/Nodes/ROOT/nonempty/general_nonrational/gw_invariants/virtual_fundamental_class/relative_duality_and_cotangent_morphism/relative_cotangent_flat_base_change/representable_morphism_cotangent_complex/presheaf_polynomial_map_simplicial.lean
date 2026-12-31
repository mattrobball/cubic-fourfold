module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv_simplicial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_cotangent_cochain_complex_public.augmentedModule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_map_simplicial_public.PolyG

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite
open PresheafPolynomial

universe w

/-- Left adjoint of the presheaf polynomial adjunction (abbreviation for pointwise formulas). -/
abbrev PolyL {C : Type w} [SmallCategory C] (A : Cᵒᵖ ⥤ CommRingCat.{w}) :=
  Adjunction.leftAdjointOfEquiv (homEquiv A) (private_decl% (homEquiv_natural A))

/-- Right adjoint (forgetful) of the presheaf polynomial adjunction. -/
abbrev PolyR {C : Type w} [SmallCategory C] (A : Cᵒᵖ ⥤ CommRingCat.{w}) :=
  forgetFunctor A



/-- Auxiliary: stage maps fix coefficients, second side. -/
theorem presheafPolynomialStageMapAuxC' {D : Type w} [SmallCategory D]
    {A' B' : Dᵒᵖ ⥤ CommRingCat.{w}} (φ' : A' ⟶ B') (U : D) (k : ℕ) (a' : ↥(A'.obj (op U))) :
    PresheafPolynomial.stageEquiv φ' (op U) (k + 1) (MvPolynomial.C a') = MvPolynomial.C a' := by
  induction k with
  | zero =>
    show (MvPolynomial.renameEquiv (A'.obj (op U)) (PresheafPolynomial.stageEquiv φ' (op U) 0).toEquiv).toRingEquiv (MvPolynomial.C a') = _
    simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
  | succ k ih =>
    cases k with
    | zero =>
      show (MvPolynomial.renameEquiv (A'.obj (op U)) (PresheafPolynomial.stageEquiv φ' (op U) 1).toEquiv).toRingEquiv (MvPolynomial.C a') = _
      simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]
    | succ k =>
      show (MvPolynomial.renameEquiv (A'.obj (op U)) (PresheafPolynomial.stageEquiv φ' (op U) (k + 2)).toEquiv).toRingEquiv (MvPolynomial.C a') = _
      simp only [AlgEquiv.coe_toRingEquiv, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_C]

/-- Auxiliary: stage map inverses fix coefficients, second side. -/
theorem presheafPolynomialStageMapAuxCsymm {D : Type w} [SmallCategory D]
    {A' B' : Dᵒᵖ ⥤ CommRingCat.{w}} (φ' : A' ⟶ B') (U : D) (k : ℕ) (a' : ↥(A'.obj (op U))) :
    (PresheafPolynomial.stageEquiv φ' (op U) (k + 1)).symm (MvPolynomial.C a') = MvPolynomial.C a' := by
  have h := presheafPolynomialStageMapAuxC' φ' U k a'
  rw [← h]
  exact RingEquiv.symm_apply_apply _ _

/-- Auxiliary: `d = 0` case of `presheafPolynomialStageMapAuxFace`. -/
private theorem presheafPolynomialStageMapAuxFace_zero {C D : Type w} [SmallCategory C] [SmallCategory D]
    {A B : Cᵒᵖ ⥤ CommRingCat.{w}} {A' B' : Dᵒᵖ ⥤ CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') {V : C} {U : D}
    (α : A.obj (op V) →+* A'.obj (op U)) (β : B.obj (op V) →+* B'.obj (op U))
    (h : (φ'.app (op U)).hom.comp α = β.comp (φ.app (op V)).hom) :
 ∀ (i : Fin 2)
      (x : ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk 1))).left.right.obj (op V)),
      (PresheafPolynomial.stageEquiv φ' (op U) 1).symm
          (TauCeti.PolynomialResolution.map α β 1
            (PresheafPolynomial.stageEquiv φ (op V) 1
              (((presheafCotangentAugmentedStages φ).map (SimplexCategory.δ i).op).left.right.app (op V) x))) =
        ((presheafCotangentAugmentedStages φ').map (SimplexCategory.δ i).op).left.right.app (op U)
          ((PresheafPolynomial.stageEquiv φ' (op U) 2).symm
            (TauCeti.PolynomialResolution.map α β 2
              (PresheafPolynomial.stageEquiv φ (op V) 2 x))) := by
  -- Conversions from augmented stages to the comonad resolution.
  have hAugLeftMap : ∀ {p q : SimplexCategoryᵒᵖ} (g : p ⟶ q),
      ((presheafCotangentAugmentedStages φ).map g).left =
        (((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.map g) :=
    fun {p q} g => rfl
  have hAugLeftMap' : ∀ {p q : SimplexCategoryᵒᵖ} (g : p ⟶ q),
      ((presheafCotangentAugmentedStages φ').map g).left =
        (((PresheafPolynomial.resolution A').obj (Under.mk φ')).left.map g) :=
    fun {p q} g => rfl
  have hAugLeftObj : ∀ (p : SimplexCategoryᵒᵖ),
      ((presheafCotangentAugmentedStages φ).obj p).left =
        (((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.obj p) :=
    fun p => rfl
  have hSimpFace : ∀ (d : ℕ) (i : Fin (d + 2)),
      ((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.δ i)
        = (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A)
            (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionFace (d + 1) i).app
          (Under.mk φ))) :=
    fun d i => CategoryTheory.Comonad.simplicialResolution_δ _ _ i
  have hSimpFace' : ∀ (d : ℕ) (i : Fin (d + 2)),
      ((((PresheafPolynomial.resolution A').obj (Under.mk φ')).left.δ i)
        = (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A')
            (PresheafPolynomial.homEquiv_natural A')).toComonad.resolutionFace (d + 1) i).app
          (Under.mk φ'))) :=
    fun d i => CategoryTheory.Comonad.simplicialResolution_δ _ _ i
  have hSimpDegen : ∀ (d : ℕ) (i : Fin (d + 1)),
      ((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.σ i)
        = (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A)
            (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionDegeneracy d i).app
          (Under.mk φ))) :=
    fun d i => CategoryTheory.Comonad.simplicialResolution_σ _ _ i
  have hSimpDegen' : ∀ (d : ℕ) (i : Fin (d + 1)),
      ((((PresheafPolynomial.resolution A').obj (Under.mk φ')).left.σ i)
        = (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A')
            (PresheafPolynomial.homEquiv_natural A')).toComonad.resolutionDegeneracy d i).app
          (Under.mk φ'))) :=
    fun d i => CategoryTheory.Comonad.simplicialResolution_σ _ _ i
  -- Pointwise formulas for the presheaf polynomial comonad at `op V`.
  have hGepsC : ∀ {Y : Under A} (a : ↥(A.obj (op V))),
      ((PolyG A).ε.app Y).right.app (op V) (MvPolynomial.C a) = (Y.hom.app (op V)) a := by
    intro Y a
    have hw : ((PolyG A).obj Y).hom ≫ ((PolyG A).ε.app Y).right = Y.hom :=
      Under.w ((PolyG A).ε.app Y)
    have h2 := congrArg (fun f : A ⟶ Y.right => f.app (op V)) hw
    simp only [NatTrans.comp_app] at h2
    have h3 := congrArg (fun f : A.obj (op V) ⟶ Y.right.obj (op V) => f a) h2
    exact h3
  have hGepsX : ∀ {Y : Under A} (x : ↥(Y.right.obj (op V))),
      ((PolyG A).ε.app Y).right.app (op V) (MvPolynomial.X x) = x := by
    intro Y x
    have h1 : ((PolyG A).ε.app Y).right.app (op V) (MvPolynomial.X x) =
        ((homEquiv A ((PolyR A).obj Y) Y) ((PolyG A).ε.app Y)).app (op V) x := rfl
    rw [h1]
    rw [Adjunction.toComonad_ε, Adjunction.adjunctionOfEquivLeft_counit_app]
    simp only [Equiv.apply_symm_apply]
    rfl
  have hGdeltaC : ∀ {Y : Under A} (a : ↥(A.obj (op V))),
      ((PolyG A).δ.app Y).right.app (op V) (MvPolynomial.C a) = MvPolynomial.C a := by
    intro Y a
    have hw : ((PolyG A).obj Y).hom ≫ ((PolyG A).δ.app Y).right =
        ((PolyG A).obj ((PolyG A).obj Y)).hom := Under.w ((PolyG A).δ.app Y)
    have h2 := congrArg (fun f : A ⟶ ((PolyG A).obj ((PolyG A).obj Y)).right => f.app (op V)) hw
    simp only [NatTrans.comp_app] at h2
    have h3 := congrArg (fun f : A.obj (op V) ⟶ ((PolyG A).obj ((PolyG A).obj Y)).right.obj (op V) => f a) h2
    exact h3
  have hGdeltaX : ∀ {Y : Under A} (x : ↥(Y.right.obj (op V))),
      ((PolyG A).δ.app Y).right.app (op V) (MvPolynomial.X x) =
        MvPolynomial.X (MvPolynomial.X x) := by
    intro Y x
    have h1 : ((PolyG A).δ.app Y).right.app (op V) (MvPolynomial.X x) =
        ((homEquiv A ((PolyR A).obj Y) ((PolyG A).obj ((PolyG A).obj Y))) ((PolyG A).δ.app Y)).app (op V) x := rfl
    rw [h1]
    have hbase : (PolyG A).δ.app Y = (PolyL A).map ((PolyAdj A).unit.app ((PolyR A).obj Y)) := rfl
    rw [hbase, Adjunction.adjunctionOfEquivLeft_unit_app, Adjunction.leftAdjointOfEquiv_map]
    erw [Equiv.apply_symm_apply]
    rfl
  have hGmapC : ∀ {Y Z : Under A} (k : Y ⟶ Z) (a : ↥(A.obj (op V))),
      ((PolyG A).map k).right.app (op V) (MvPolynomial.C a) = MvPolynomial.C a := by
    intro Y Z k a
    have hw : ((PolyG A).obj Y).hom ≫ ((PolyG A).map k).right = ((PolyG A).obj Z).hom :=
      Under.w ((PolyG A).map k)
    have h2 := congrArg (fun f : A ⟶ ((PolyG A).obj Z).right => f.app (op V)) hw
    simp only [NatTrans.comp_app] at h2
    have h3 := congrArg (fun f : A.obj (op V) ⟶ ((PolyG A).obj Z).right.obj (op V) => f a) h2
    exact h3
  have hGmapX : ∀ {Y Z : Under A} (k : Y ⟶ Z) (x : ↥(Y.right.obj (op V))),
      ((PolyG A).map k).right.app (op V) (MvPolynomial.X x) =
        MvPolynomial.X ((k.right.app (op V)) x) := by
    intro Y Z k x
    have h1 : ((PolyG A).map k).right.app (op V) (MvPolynomial.X x) =
        ((homEquiv A ((PolyR A).obj Y) ((PolyG A).obj Z)) ((PolyG A).map k)).app (op V) x := rfl
    rw [h1]
    change ((homEquiv A ((PolyR A).obj Y) ((PolyG A).obj Z)) ((PolyL A).map ((PolyR A).map k))).app (op V) x = _
    rw [Adjunction.leftAdjointOfEquiv_map]
    change ((homEquiv A ((PolyR A).obj Y) (freeObj A ((PolyR A).obj Z))) ((homEquiv A ((PolyR A).obj Y) (freeObj A ((PolyR A).obj Z))).symm ((PolyR A).map k ≫ (homEquiv A ((PolyR A).obj Z) (freeObj A ((PolyR A).obj Z))) (𝟙 _)))).app (op V) x = _
    simp only [Equiv.apply_symm_apply]
    rfl
  -- Pointwise formulas at `op U` for the `φ'`-side comonad.
  have hGepsC' : ∀ {Y : Under A'} (a : ↥(A'.obj (op U))),
      (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).ε.app Y).right.app (op U) (MvPolynomial.C a) = (Y.hom.app (op U)) a := by
    intro Y a
    have hw : (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Y).hom ≫ (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).ε.app Y).right = Y.hom :=
      Under.w (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).ε.app Y)
    have h2 := congrArg (fun f : A' ⟶ Y.right => f.app (op U)) hw
    simp only [NatTrans.comp_app] at h2
    have h3 := congrArg (fun f : A'.obj (op U) ⟶ Y.right.obj (op U) => f a) h2
    exact h3
  have hGepsX' : ∀ {Y : Under A'} (x : ↥(Y.right.obj (op U))),
      (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).ε.app Y).right.app (op U) (MvPolynomial.X x) = x := by
    intro Y x
    have h1 : (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).ε.app Y).right.app (op U) (MvPolynomial.X x) =
        ((homEquiv A' ((forgetFunctor A').obj Y) Y) (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).ε.app Y)).app (op U) x := rfl
    rw [h1]
    rw [Adjunction.toComonad_ε, Adjunction.adjunctionOfEquivLeft_counit_app]
    simp only [Equiv.apply_symm_apply]
    rfl
  have hGdeltaC' : ∀ {Y : Under A'} (a : ↥(A'.obj (op U))),
      (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).δ.app Y).right.app (op U) (MvPolynomial.C a) = MvPolynomial.C a := by
    intro Y a
    have hw : (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Y).hom ≫ (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).δ.app Y).right =
        (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Y)).hom := Under.w (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).δ.app Y)
    have h2 := congrArg (fun f : A' ⟶ (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Y)).right => f.app (op U)) hw
    simp only [NatTrans.comp_app] at h2
    have h3 := congrArg (fun f : A'.obj (op U) ⟶ (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Y)).right.obj (op U) => f a) h2
    exact h3
  have hGdeltaX' : ∀ {Y : Under A'} (x : ↥(Y.right.obj (op U))),
      (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).δ.app Y).right.app (op U) (MvPolynomial.X x) =
        MvPolynomial.X (MvPolynomial.X x) := by
    intro Y x
    have h1 : (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).δ.app Y).right.app (op U) (MvPolynomial.X x) =
        ((homEquiv A' ((forgetFunctor A').obj Y) (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Y))) (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).δ.app Y)).app (op U) x := rfl
    rw [h1]
    have hbase : (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).δ.app Y) = (PolyL A').map (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).unit.app ((forgetFunctor A').obj Y))) := rfl
    rw [hbase, Adjunction.adjunctionOfEquivLeft_unit_app, Adjunction.leftAdjointOfEquiv_map]
    erw [Equiv.apply_symm_apply]
    rfl
  have hGmapC' : ∀ {Y Z : Under A'} (k : Y ⟶ Z) (a : ↥(A'.obj (op U))),
      (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).map k).right.app (op U) (MvPolynomial.C a) = MvPolynomial.C a := by
    intro Y Z k a
    have hw : (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Y).hom ≫ (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).map k).right = (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Z).hom :=
      Under.w (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).map k)
    have h2 := congrArg (fun f : A' ⟶ (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Z).right => f.app (op U)) hw
    simp only [NatTrans.comp_app] at h2
    have h3 := congrArg (fun f : A'.obj (op U) ⟶ (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Z).right.obj (op U) => f a) h2
    exact h3
  have hGmapX' : ∀ {Y Z : Under A'} (k : Y ⟶ Z) (x : ↥(Y.right.obj (op U))),
      (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).map k).right.app (op U) (MvPolynomial.X x) =
        MvPolynomial.X ((k.right.app (op U)) x) := by
    intro Y Z k x
    have h1 : (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).map k).right.app (op U) (MvPolynomial.X x) =
        ((homEquiv A' ((forgetFunctor A').obj Y) (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Z)) (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).map k)).app (op U) x := rfl
    rw [h1]
    change ((homEquiv A' ((forgetFunctor A').obj Y) (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Z)) ((PolyL A').map ((forgetFunctor A').map k))).app (op U) x = _
    rw [Adjunction.leftAdjointOfEquiv_map]
    change ((homEquiv A' ((forgetFunctor A').obj Y) (freeObj A' ((forgetFunctor A').obj Z))) ((homEquiv A' ((forgetFunctor A').obj Y) (freeObj A' ((forgetFunctor A').obj Z))).symm ((forgetFunctor A').map k ≫ (homEquiv A' ((forgetFunctor A').obj Z) (freeObj A' ((forgetFunctor A').obj Z))) (𝟙 _)))).app (op U) x = _
    simp only [Equiv.apply_symm_apply]
    rfl
  -- Pointwise formulas for the varying-base map μ.
  have hMuC : ∀ (k : ℕ) (a : ↥(A.obj (op V))),
      TauCeti.PolynomialResolution.map
        (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra)
        (C := @CommAlgCat.of (A'.obj (op U)) _ (B'.obj (op U)) _ (φ'.app (op U)).hom.toAlgebra)
        α β (k + 1) (MvPolynomial.C a) =
        MvPolynomial.C (α a) := by
    intro k a
    simp [TauCeti.PolynomialResolution.map_stage_succ]
  have hMuX : ∀ (k : ℕ) (s : TauCeti.PolynomialResolution.stage (A.obj (op V))
      (@CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra) k),
      TauCeti.PolynomialResolution.map
        (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra)
        (C := @CommAlgCat.of (A'.obj (op U)) _ (B'.obj (op U)) _ (φ'.app (op U)).hom.toAlgebra)
        α β (k + 1) (MvPolynomial.X s) =
        MvPolynomial.X (TauCeti.PolynomialResolution.map
        (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra)
        (C := @CommAlgCat.of (A'.obj (op U)) _ (B'.obj (op U)) _ (φ'.app (op U)).hom.toAlgebra)
        α β k s) := by
    intro k s
    simp [TauCeti.PolynomialResolution.map_stage_succ]
  -- Literal stage identifications (indices 1 and 2) as renames.
  have he1 : PresheafPolynomial.stageEquiv φ (op V) 1 =
      (MvPolynomial.renameEquiv (A.obj (op V)) (PresheafPolynomial.stageEquiv φ (op V) 0).toEquiv).toRingEquiv :=
    rfl
  have he2 : PresheafPolynomial.stageEquiv φ (op V) 2 =
      (MvPolynomial.renameEquiv (A.obj (op V)) (PresheafPolynomial.stageEquiv φ (op V) 1).toEquiv).toRingEquiv :=
    rfl
  have he1' : PresheafPolynomial.stageEquiv φ' (op U) 1 =
      (MvPolynomial.renameEquiv (A'.obj (op U)) (PresheafPolynomial.stageEquiv φ' (op U) 0).toEquiv).toRingEquiv :=
    rfl
  have he2' : PresheafPolynomial.stageEquiv φ' (op U) 2 =
      (MvPolynomial.renameEquiv (A'.obj (op U)) (PresheafPolynomial.stageEquiv φ' (op U) 1).toEquiv).toRingEquiv :=
    rfl
  -- Pointwise computations of the literal stage maps on coefficients.
  have he1C : ∀ (a : ↥(A.obj (op V))),
      PresheafPolynomial.stageEquiv φ (op V) 1 (MvPolynomial.C a) = MvPolynomial.C a := by
    intro a
    rw [he1]
    simp
    erw [MvPolynomial.rename_C]
  have he2C : ∀ (a : ↥(A.obj (op V))),
      PresheafPolynomial.stageEquiv φ (op V) 2 (MvPolynomial.C a) = MvPolynomial.C a := by
    intro a
    rw [he2]
    simp
    erw [MvPolynomial.rename_C]
  have he1C' : ∀ (a' : ↥(A'.obj (op U))),
      PresheafPolynomial.stageEquiv φ' (op U) 1 (MvPolynomial.C a') = MvPolynomial.C a' := by
    intro a'
    rw [he1']
    simp
    erw [MvPolynomial.rename_C]
  have he2C' : ∀ (a' : ↥(A'.obj (op U))),
      PresheafPolynomial.stageEquiv φ' (op U) 2 (MvPolynomial.C a') = MvPolynomial.C a' := by
    intro a'
    rw [he2']
    simp
    erw [MvPolynomial.rename_C]
  have he1symmC : ∀ (a' : ↥(A'.obj (op U))),
      (PresheafPolynomial.stageEquiv φ' (op U) 1).symm (MvPolynomial.C a') = MvPolynomial.C a' := by
    intro a'
    rw [← he1C' a']
    exact RingEquiv.symm_apply_apply _ _
  have he2symmC : ∀ (a' : ↥(A'.obj (op U))),
      (PresheafPolynomial.stageEquiv φ' (op U) 2).symm (MvPolynomial.C a') = MvPolynomial.C a' := by
    intro a'
    rw [← he2C' a']
    exact RingEquiv.symm_apply_apply _ _
  -- Structure maps of stage-one objects are coefficient inclusion.
  have he1X : ∀ (s : ↥(B.obj (op V))),
      PresheafPolynomial.stageEquiv φ (op V) 1 (MvPolynomial.X s) = MvPolynomial.X s := by
    intro s
    show (MvPolynomial.renameEquiv (A.obj (op V)) (PresheafPolynomial.stageEquiv φ (op V) 0).toEquiv).toRingEquiv (MvPolynomial.X s) = _
    simp
    erw [MvPolynomial.rename_X]
    rfl
  have he2X : ∀ (s : MvPolynomial (B.obj (op V)) (A.obj (op V))),
      PresheafPolynomial.stageEquiv φ (op V) 2 (MvPolynomial.X s) =
        MvPolynomial.X (PresheafPolynomial.stageEquiv φ (op V) 1 s) := by
    intro s
    show (MvPolynomial.renameEquiv (A.obj (op V)) (PresheafPolynomial.stageEquiv φ (op V) 1).toEquiv).toRingEquiv (MvPolynomial.X s) = _
    simp
    erw [MvPolynomial.rename_X]
  have he1X' : ∀ (s : ↥(B'.obj (op U))),
      PresheafPolynomial.stageEquiv φ' (op U) 1 (MvPolynomial.X s) = MvPolynomial.X s := by
    intro s
    show (MvPolynomial.renameEquiv (A'.obj (op U)) (PresheafPolynomial.stageEquiv φ' (op U) 0).toEquiv).toRingEquiv (MvPolynomial.X s) = _
    simp
    erw [MvPolynomial.rename_X]
    rfl
  have he2X' : ∀ (s : MvPolynomial (B'.obj (op U)) (A'.obj (op U))),
      PresheafPolynomial.stageEquiv φ' (op U) 2 (MvPolynomial.X s) =
        MvPolynomial.X (PresheafPolynomial.stageEquiv φ' (op U) 1 s) := by
    intro s
    show (MvPolynomial.renameEquiv (A'.obj (op U)) (PresheafPolynomial.stageEquiv φ' (op U) 1).toEquiv).toRingEquiv (MvPolynomial.X s) = _
    simp
    erw [MvPolynomial.rename_X]
  have he1symmX' : ∀ (s : ↥(B'.obj (op U))),
      (PresheafPolynomial.stageEquiv φ' (op U) 1).symm (MvPolynomial.X s) =
        MvPolynomial.X s := by
    intro s
    show (MvPolynomial.renameEquiv (A'.obj (op U)) (PresheafPolynomial.stageEquiv φ' (op U) 0).toEquiv).toRingEquiv.symm (MvPolynomial.X s) = _
    simp
    rfl
  have he2symmX' : ∀ (t : MvPolynomial (B'.obj (op U)) (A'.obj (op U))),
      (PresheafPolynomial.stageEquiv φ' (op U) 2).symm (MvPolynomial.X t) =
        MvPolynomial.X ((PresheafPolynomial.stageEquiv φ' (op U) 1).symm t) := by
    intro t
    show (MvPolynomial.renameEquiv (A'.obj (op U)) (PresheafPolynomial.stageEquiv φ' (op U) 1).toEquiv).toRingEquiv.symm (MvPolynomial.X t) = _
    simp
  have hStruct : ∀ (a : ↥(A.obj (op V))),
      ((((PolyG A).resolutionStage 1).obj (Under.mk φ)).hom.app (op V)) a = MvPolynomial.C a :=
    fun a => rfl
  have hStruct' : ∀ (a' : ↥(A'.obj (op U))),
      ((((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad.resolutionStage 1).obj (Under.mk φ')).hom.app (op U)) a' = MvPolynomial.C a' :=
    fun a' => rfl
  -- Augmentation compatibility (needs `h`): β ∘ ε = ε' ∘ (e'_1).symm ∘ μ_1 ∘ e_1 pointwise.
  have hAug : ∀ (s : MvPolynomial (B.obj (op V)) (A.obj (op V))),
      β (((PolyG A).ε.app (Under.mk φ)).right.app (op V) s) =
        (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad.ε.app (Under.mk φ')).right.app (op U))
          ((PresheafPolynomial.stageEquiv φ' (op U) 1).symm
          (TauCeti.PolynomialResolution.map
            (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra)
            (C := @CommAlgCat.of (A'.obj (op U)) _ (B'.obj (op U)) _ (φ'.app (op U)).hom.toAlgebra)
            α β 1 (PresheafPolynomial.stageEquiv φ (op V) 1 s))) := by
    intro s
    induction s using MvPolynomial.induction_on with
    | C a =>
      erw [hGepsC, he1C, hMuC, he1symmC, hGepsC']
      exact (DFunLike.congr_fun h a).symm
    | add p q ihp ihq =>
      erw [map_add, map_add, map_add, map_add, map_add, map_add, ihp, ihq]
    | mul_X p n ihp =>
      erw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
      erw [ihp]
      erw [hGepsX, he1X, hMuX, TauCeti.PolynomialResolution.map_stage_zero, he1symmX', hGepsX']

  intro i x
  have hhom : (PresheafPolynomial.stageEquiv φ' (op U) 1).symm.toRingHom.comp
          ((TauCeti.PolynomialResolution.map α β 1).comp
          ((PresheafPolynomial.stageEquiv φ (op V) 1).toRingHom.comp
          ((((presheafCotangentAugmentedStages φ).map (SimplexCategory.δ i).op).left.right.app (op V)).hom))) =
        ((((presheafCotangentAugmentedStages φ').map (SimplexCategory.δ i).op).left.right.app (op U)).hom).comp
          ((PresheafPolynomial.stageEquiv φ' (op U) 2).symm.toRingHom.comp
          ((TauCeti.PolynomialResolution.map α β 2).comp
          (PresheafPolynomial.stageEquiv φ (op V) 2).toRingHom)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        fin_cases i
        · show (PresheafPolynomial.stageEquiv φ' (op U) 1).symm
              (TauCeti.PolynomialResolution.map α β 1
              (PresheafPolynomial.stageEquiv φ (op V) 1
              ((((presheafCotangentAugmentedStages φ).map (SimplexCategory.δ ⟨0, by norm_num⟩).op).left.right.app (op V) (MvPolynomial.C a))))) =
            ((((presheafCotangentAugmentedStages φ').map (SimplexCategory.δ ⟨0, by norm_num⟩).op).left.right.app (op U))
              ((PresheafPolynomial.stageEquiv φ' (op U) 2).symm
              (TauCeti.PolynomialResolution.map α β 2
              (PresheafPolynomial.stageEquiv φ (op V) 2 (MvPolynomial.C a)))))
          rw [hAugLeftMap, hAugLeftMap']
          simp only [← CategoryTheory.SimplicialObject.δ_def]
          rw [hSimpFace, hSimpFace']
          erw [CategoryTheory.Comonad.resolutionFace_zero_app]
          erw [hGepsC]
          erw [CategoryTheory.Comonad.resolutionFace_zero_app]
          erw [hStruct]
          erw [he1C, hMuC, he1symmC, he2C, hMuC, he2symmC, hGepsC', hStruct']
        · show (PresheafPolynomial.stageEquiv φ' (op U) 1).symm
              (TauCeti.PolynomialResolution.map α β 1
              (PresheafPolynomial.stageEquiv φ (op V) 1
              ((((presheafCotangentAugmentedStages φ).map (SimplexCategory.δ (Fin.succ ⟨0, by norm_num⟩)).op).left.right.app (op V) (MvPolynomial.C a))))) =
            ((((presheafCotangentAugmentedStages φ').map (SimplexCategory.δ (Fin.succ ⟨0, by norm_num⟩)).op).left.right.app (op U))
              ((PresheafPolynomial.stageEquiv φ' (op U) 2).symm
              (TauCeti.PolynomialResolution.map α β 2
              (PresheafPolynomial.stageEquiv φ (op V) 2 (MvPolynomial.C a)))))
          rw [hAugLeftMap, hAugLeftMap']
          simp only [← CategoryTheory.SimplicialObject.δ_def]
          rw [hSimpFace, hSimpFace']
          erw [CategoryTheory.Comonad.resolutionFace_succ_app]
          erw [hGmapC]
          erw [CategoryTheory.Comonad.resolutionFace_succ_app]
          erw [he2C, hMuC, he2symmC]
          erw [hGmapC']
          erw [he1C, hMuC, he1symmC]
      · intro s
        fin_cases i
        · show (PresheafPolynomial.stageEquiv φ' (op U) 1).symm
              (TauCeti.PolynomialResolution.map α β 1
              (PresheafPolynomial.stageEquiv φ (op V) 1
              ((((presheafCotangentAugmentedStages φ).map (SimplexCategory.δ ⟨0, by norm_num⟩).op).left.right.app (op V) (MvPolynomial.X s))))) =
            ((((presheafCotangentAugmentedStages φ').map (SimplexCategory.δ ⟨0, by norm_num⟩).op).left.right.app (op U))
              ((PresheafPolynomial.stageEquiv φ' (op U) 2).symm
              (TauCeti.PolynomialResolution.map α β 2
              (PresheafPolynomial.stageEquiv φ (op V) 2 (MvPolynomial.X s)))))
          rw [hAugLeftMap, hAugLeftMap']
          simp only [← CategoryTheory.SimplicialObject.δ_def]
          rw [hSimpFace, hSimpFace']
          erw [CategoryTheory.Comonad.resolutionFace_zero_app]
          erw [hGepsX]
          erw [CategoryTheory.Comonad.resolutionFace_zero_app]
          erw [he2X, hMuX, he2symmX', hGepsX']
        · show (PresheafPolynomial.stageEquiv φ' (op U) 1).symm
              (TauCeti.PolynomialResolution.map α β 1
              (PresheafPolynomial.stageEquiv φ (op V) 1
              ((((presheafCotangentAugmentedStages φ).map (SimplexCategory.δ (Fin.succ ⟨0, by norm_num⟩)).op).left.right.app (op V) (MvPolynomial.X s))))) =
            ((((presheafCotangentAugmentedStages φ').map (SimplexCategory.δ (Fin.succ ⟨0, by norm_num⟩)).op).left.right.app (op U))
              ((PresheafPolynomial.stageEquiv φ' (op U) 2).symm
              (TauCeti.PolynomialResolution.map α β 2
              (PresheafPolynomial.stageEquiv φ (op V) 2 (MvPolynomial.X s)))))
          rw [hAugLeftMap, hAugLeftMap']
          simp only [← CategoryTheory.SimplicialObject.δ_def]
          rw [hSimpFace, hSimpFace']
          erw [CategoryTheory.Comonad.resolutionFace_succ_app]
          erw [hGmapX]
          erw [CategoryTheory.Comonad.resolutionFace_succ_app]
          erw [he2X, hMuX, he2symmX']
          erw [hGmapX']
          erw [he1X, hMuX, TauCeti.PolynomialResolution.map_stage_zero, he1symmX']
          erw [CategoryTheory.Comonad.resolutionFace_zero_app]
          erw [CategoryTheory.Comonad.resolutionFace_zero_app]
          erw [hAug s]
          rfl
  exact DFunLike.congr_fun hhom x

/-- Auxiliary: face generator case for the simplicial polynomial map. -/
theorem presheafPolynomialStageMapAuxFace {C D : Type w} [SmallCategory C] [SmallCategory D]
    {A B : Cᵒᵖ ⥤ CommRingCat.{w}} {A' B' : Dᵒᵖ ⥤ CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') {V : C} {U : D}
    (α : A.obj (op V) →+* A'.obj (op U)) (β : B.obj (op V) →+* B'.obj (op U))
    (h : (φ'.app (op U)).hom.comp α = β.comp (φ.app (op V)).hom) :
 ∀ (d : ℕ) (i : Fin (d + 2))
      (x : ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk (d + 1)))).left.right.obj (op V)),
      (PresheafPolynomial.stageEquiv φ' (op U) (d + 1)).symm
          (TauCeti.PolynomialResolution.map α β (d + 1)
            (PresheafPolynomial.stageEquiv φ (op V) (d + 1)
              (((presheafCotangentAugmentedStages φ).map (SimplexCategory.δ i).op).left.right.app (op V) x))) =
        ((presheafCotangentAugmentedStages φ').map (SimplexCategory.δ i).op).left.right.app (op U)
          ((PresheafPolynomial.stageEquiv φ' (op U) (d + 2)).symm
            (TauCeti.PolynomialResolution.map α β (d + 2)
              (PresheafPolynomial.stageEquiv φ (op V) (d + 2) x))) := by
  intro d
  cases d with
  | zero => exact presheafPolynomialStageMapAuxFace_zero φ φ' α β h
  | succ d =>
    have hAugLeftMap : ∀ {p q : SimplexCategoryᵒᵖ} (g : p ⟶ q),
        ((presheafCotangentAugmentedStages φ).map g).left =
          (((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.map g) :=
      fun {p q} g => rfl
    have hAugLeftMap' : ∀ {p q : SimplexCategoryᵒᵖ} (g : p ⟶ q),
        ((presheafCotangentAugmentedStages φ').map g).left =
          (((PresheafPolynomial.resolution A').obj (Under.mk φ')).left.map g) :=
      fun {p q} g => rfl
    intro i x
    -- Apply `e'` to both sides to reduce to `TauCeti.PolynomialResolution` at stage `d+2`.
    apply_fun (PresheafPolynomial.stageEquiv φ' (op U) (d + 2))
    simp only [RingEquiv.apply_symm_apply]
    have hface := TauCeti.PolynomialResolution.map_face (R := A.obj (op V))
      (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra)
      (C := @CommAlgCat.of (A'.obj (op U)) _ (B'.obj (op U)) _ (φ'.app (op U)).hom.toAlgebra)
      α β (by
        apply RingHom.ext
        intro a
        exact DFunLike.congr_fun h.symm a) (d + 2) i
    rw [hAugLeftMap, hAugLeftMap']
    erw [presheafPolynomialStageEquiv_face φ (d + 1) i x]
    erw [presheafPolynomialStageEquiv_face φ' (d + 1) i
      ((PresheafPolynomial.stageEquiv φ' (op U) (d + 3)).symm
        (TauCeti.PolynomialResolution.map α β (d + 3)
          (PresheafPolynomial.stageEquiv φ (op V) (d + 3) x)))]
    simp only [RingEquiv.apply_symm_apply]
    exact RingHom.congr_fun hface (PresheafPolynomial.stageEquiv φ (op V) (d + 3) x)

/-- For a commuting square of evaluated ring maps, the transported polynomial map
commutes with the degeneracy from simplicial degree `d` to `d + 1`. The map in
degree `n` is transported from polynomial resolution stage `n + 1`. -/
theorem presheafPolynomialStageMapAuxDegen {C D : Type w} [SmallCategory C] [SmallCategory D]
    {A B : Cᵒᵖ ⥤ CommRingCat.{w}} {A' B' : Dᵒᵖ ⥤ CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') {V : C} {U : D}
    (α : A.obj (op V) →+* A'.obj (op U)) (β : B.obj (op V) →+* B'.obj (op U))
    (h : (φ'.app (op U)).hom.comp α = β.comp (φ.app (op V)).hom) :
    let μ := fun (n : ℕ)
        (x : ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n))).left.right.obj (op V)) =>
      (PresheafPolynomial.stageEquiv φ' (op U) (n + 1)).symm
        (TauCeti.PolynomialResolution.map α β (n + 1)
          (PresheafPolynomial.stageEquiv φ (op V) (n + 1) x))
    ∀ (d : ℕ) (i : Fin (d + 1))
      (x : ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk d))).left.right.obj (op V)),
      μ (d + 1) (((presheafCotangentAugmentedStages φ).map (SimplexCategory.σ i).op).left.right.app (op V) x) =
        ((presheafCotangentAugmentedStages φ').map (SimplexCategory.σ i).op).left.right.app (op U)
          (μ d x) := by
  -- Conversions from augmented stages to the comonad resolution.
  have hAugLeftMap : ∀ {p q : SimplexCategoryᵒᵖ} (g : p ⟶ q),
      ((presheafCotangentAugmentedStages φ).map g).left =
        (((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.map g) :=
    fun {p q} g => rfl
  have hAugLeftMap' : ∀ {p q : SimplexCategoryᵒᵖ} (g : p ⟶ q),
      ((presheafCotangentAugmentedStages φ').map g).left =
        (((PresheafPolynomial.resolution A').obj (Under.mk φ')).left.map g) :=
    fun {p q} g => rfl
  have hAugLeftObj : ∀ (p : SimplexCategoryᵒᵖ),
      ((presheafCotangentAugmentedStages φ).obj p).left =
        (((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.obj p) :=
    fun p => rfl
  have hSimpFace : ∀ (d : ℕ) (i : Fin (d + 2)),
      ((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.δ i)
        = (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A)
            (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionFace (d + 1) i).app
          (Under.mk φ))) :=
    fun d i => CategoryTheory.Comonad.simplicialResolution_δ _ _ i
  have hSimpFace' : ∀ (d : ℕ) (i : Fin (d + 2)),
      ((((PresheafPolynomial.resolution A').obj (Under.mk φ')).left.δ i)
        = (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A')
            (PresheafPolynomial.homEquiv_natural A')).toComonad.resolutionFace (d + 1) i).app
          (Under.mk φ'))) :=
    fun d i => CategoryTheory.Comonad.simplicialResolution_δ _ _ i
  have hSimpDegen : ∀ (d : ℕ) (i : Fin (d + 1)),
      ((((PresheafPolynomial.resolution A).obj (Under.mk φ)).left.σ i)
        = (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A)
            (PresheafPolynomial.homEquiv_natural A)).toComonad.resolutionDegeneracy d i).app
          (Under.mk φ))) :=
    fun d i => CategoryTheory.Comonad.simplicialResolution_σ _ _ i
  have hSimpDegen' : ∀ (d : ℕ) (i : Fin (d + 1)),
      ((((PresheafPolynomial.resolution A').obj (Under.mk φ')).left.σ i)
        = (((Adjunction.adjunctionOfEquivLeft (PresheafPolynomial.homEquiv A')
            (PresheafPolynomial.homEquiv_natural A')).toComonad.resolutionDegeneracy d i).app
          (Under.mk φ'))) :=
    fun d i => CategoryTheory.Comonad.simplicialResolution_σ _ _ i
  -- Pointwise formulas for the presheaf polynomial comonad at `op V`.
  have hGepsC : ∀ {Y : Under A} (a : ↥(A.obj (op V))),
      ((PolyG A).ε.app Y).right.app (op V) (MvPolynomial.C a) = (Y.hom.app (op V)) a := by
    intro Y a
    have hw : ((PolyG A).obj Y).hom ≫ ((PolyG A).ε.app Y).right = Y.hom :=
      Under.w ((PolyG A).ε.app Y)
    have h2 := congrArg (fun f : A ⟶ Y.right => f.app (op V)) hw
    simp only [NatTrans.comp_app] at h2
    have h3 := congrArg (fun f : A.obj (op V) ⟶ Y.right.obj (op V) => f a) h2
    exact h3
  have hGepsX : ∀ {Y : Under A} (x : ↥(Y.right.obj (op V))),
      ((PolyG A).ε.app Y).right.app (op V) (MvPolynomial.X x) = x := by
    intro Y x
    have h1 : ((PolyG A).ε.app Y).right.app (op V) (MvPolynomial.X x) =
        ((homEquiv A ((PolyR A).obj Y) Y) ((PolyG A).ε.app Y)).app (op V) x := rfl
    rw [h1]
    rw [Adjunction.toComonad_ε, Adjunction.adjunctionOfEquivLeft_counit_app]
    simp only [Equiv.apply_symm_apply]
    rfl
  have hGdeltaC : ∀ {Y : Under A} (a : ↥(A.obj (op V))),
      ((PolyG A).δ.app Y).right.app (op V) (MvPolynomial.C a) = MvPolynomial.C a := by
    intro Y a
    have hw : ((PolyG A).obj Y).hom ≫ ((PolyG A).δ.app Y).right =
        ((PolyG A).obj ((PolyG A).obj Y)).hom := Under.w ((PolyG A).δ.app Y)
    have h2 := congrArg (fun f : A ⟶ ((PolyG A).obj ((PolyG A).obj Y)).right => f.app (op V)) hw
    simp only [NatTrans.comp_app] at h2
    have h3 := congrArg (fun f : A.obj (op V) ⟶ ((PolyG A).obj ((PolyG A).obj Y)).right.obj (op V) => f a) h2
    exact h3
  have hGdeltaX : ∀ {Y : Under A} (x : ↥(Y.right.obj (op V))),
      ((PolyG A).δ.app Y).right.app (op V) (MvPolynomial.X x) =
        MvPolynomial.X (MvPolynomial.X x) := by
    intro Y x
    have h1 : ((PolyG A).δ.app Y).right.app (op V) (MvPolynomial.X x) =
        ((homEquiv A ((PolyR A).obj Y) ((PolyG A).obj ((PolyG A).obj Y))) ((PolyG A).δ.app Y)).app (op V) x := rfl
    rw [h1]
    have hbase : (PolyG A).δ.app Y = (PolyL A).map ((PolyAdj A).unit.app ((PolyR A).obj Y)) := rfl
    rw [hbase, Adjunction.adjunctionOfEquivLeft_unit_app, Adjunction.leftAdjointOfEquiv_map]
    erw [Equiv.apply_symm_apply]
    rfl
  have hGmapC : ∀ {Y Z : Under A} (k : Y ⟶ Z) (a : ↥(A.obj (op V))),
      ((PolyG A).map k).right.app (op V) (MvPolynomial.C a) = MvPolynomial.C a := by
    intro Y Z k a
    have hw : ((PolyG A).obj Y).hom ≫ ((PolyG A).map k).right = ((PolyG A).obj Z).hom :=
      Under.w ((PolyG A).map k)
    have h2 := congrArg (fun f : A ⟶ ((PolyG A).obj Z).right => f.app (op V)) hw
    simp only [NatTrans.comp_app] at h2
    have h3 := congrArg (fun f : A.obj (op V) ⟶ ((PolyG A).obj Z).right.obj (op V) => f a) h2
    exact h3
  have hGmapX : ∀ {Y Z : Under A} (k : Y ⟶ Z) (x : ↥(Y.right.obj (op V))),
      ((PolyG A).map k).right.app (op V) (MvPolynomial.X x) =
        MvPolynomial.X ((k.right.app (op V)) x) := by
    intro Y Z k x
    have h1 : ((PolyG A).map k).right.app (op V) (MvPolynomial.X x) =
        ((homEquiv A ((PolyR A).obj Y) ((PolyG A).obj Z)) ((PolyG A).map k)).app (op V) x := rfl
    rw [h1]
    change ((homEquiv A ((PolyR A).obj Y) ((PolyG A).obj Z)) ((PolyL A).map ((PolyR A).map k))).app (op V) x = _
    rw [Adjunction.leftAdjointOfEquiv_map]
    change ((homEquiv A ((PolyR A).obj Y) (freeObj A ((PolyR A).obj Z))) ((homEquiv A ((PolyR A).obj Y) (freeObj A ((PolyR A).obj Z))).symm ((PolyR A).map k ≫ (homEquiv A ((PolyR A).obj Z) (freeObj A ((PolyR A).obj Z))) (𝟙 _)))).app (op V) x = _
    simp only [Equiv.apply_symm_apply]
    rfl
  -- Pointwise formulas at `op U` for the `φ'`-side comonad.
  have hGepsC' : ∀ {Y : Under A'} (a : ↥(A'.obj (op U))),
      (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).ε.app Y).right.app (op U) (MvPolynomial.C a) = (Y.hom.app (op U)) a := by
    intro Y a
    have hw : (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Y).hom ≫ (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).ε.app Y).right = Y.hom :=
      Under.w (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).ε.app Y)
    have h2 := congrArg (fun f : A' ⟶ Y.right => f.app (op U)) hw
    simp only [NatTrans.comp_app] at h2
    have h3 := congrArg (fun f : A'.obj (op U) ⟶ Y.right.obj (op U) => f a) h2
    exact h3
  have hGepsX' : ∀ {Y : Under A'} (x : ↥(Y.right.obj (op U))),
      (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).ε.app Y).right.app (op U) (MvPolynomial.X x) = x := by
    intro Y x
    have h1 : (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).ε.app Y).right.app (op U) (MvPolynomial.X x) =
        ((homEquiv A' ((forgetFunctor A').obj Y) Y) (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).ε.app Y)).app (op U) x := rfl
    rw [h1]
    rw [Adjunction.toComonad_ε, Adjunction.adjunctionOfEquivLeft_counit_app]
    simp only [Equiv.apply_symm_apply]
    rfl
  have hGdeltaC' : ∀ {Y : Under A'} (a : ↥(A'.obj (op U))),
      (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).δ.app Y).right.app (op U) (MvPolynomial.C a) = MvPolynomial.C a := by
    intro Y a
    have hw : (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Y).hom ≫ (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).δ.app Y).right =
        (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Y)).hom := Under.w (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).δ.app Y)
    have h2 := congrArg (fun f : A' ⟶ (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Y)).right => f.app (op U)) hw
    simp only [NatTrans.comp_app] at h2
    have h3 := congrArg (fun f : A'.obj (op U) ⟶ (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Y)).right.obj (op U) => f a) h2
    exact h3
  have hGdeltaX' : ∀ {Y : Under A'} (x : ↥(Y.right.obj (op U))),
      (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).δ.app Y).right.app (op U) (MvPolynomial.X x) =
        MvPolynomial.X (MvPolynomial.X x) := by
    intro Y x
    have h1 : (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).δ.app Y).right.app (op U) (MvPolynomial.X x) =
        ((homEquiv A' ((forgetFunctor A').obj Y) (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Y))) (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).δ.app Y)).app (op U) x := rfl
    rw [h1]
    have hbase : (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).δ.app Y) = (PolyL A').map (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).unit.app ((forgetFunctor A').obj Y))) := rfl
    rw [hbase, Adjunction.adjunctionOfEquivLeft_unit_app, Adjunction.leftAdjointOfEquiv_map]
    erw [Equiv.apply_symm_apply]
    rfl
  have hGmapC' : ∀ {Y Z : Under A'} (k : Y ⟶ Z) (a : ↥(A'.obj (op U))),
      (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).map k).right.app (op U) (MvPolynomial.C a) = MvPolynomial.C a := by
    intro Y Z k a
    have hw : (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Y).hom ≫ (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).map k).right = (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Z).hom :=
      Under.w (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).map k)
    have h2 := congrArg (fun f : A' ⟶ (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Z).right => f.app (op U)) hw
    simp only [NatTrans.comp_app] at h2
    have h3 := congrArg (fun f : A'.obj (op U) ⟶ (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Z).right.obj (op U) => f a) h2
    exact h3
  have hGmapX' : ∀ {Y Z : Under A'} (k : Y ⟶ Z) (x : ↥(Y.right.obj (op U))),
      (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).map k).right.app (op U) (MvPolynomial.X x) =
        MvPolynomial.X ((k.right.app (op U)) x) := by
    intro Y Z k x
    have h1 : (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).map k).right.app (op U) (MvPolynomial.X x) =
        ((homEquiv A' ((forgetFunctor A').obj Y) (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Z)) (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).map k)).app (op U) x := rfl
    rw [h1]
    change ((homEquiv A' ((forgetFunctor A').obj Y) (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad).obj Z)) ((PolyL A').map ((forgetFunctor A').map k))).app (op U) x = _
    rw [Adjunction.leftAdjointOfEquiv_map]
    change ((homEquiv A' ((forgetFunctor A').obj Y) (freeObj A' ((forgetFunctor A').obj Z))) ((homEquiv A' ((forgetFunctor A').obj Y) (freeObj A' ((forgetFunctor A').obj Z))).symm ((forgetFunctor A').map k ≫ (homEquiv A' ((forgetFunctor A').obj Z) (freeObj A' ((forgetFunctor A').obj Z))) (𝟙 _)))).app (op U) x = _
    simp only [Equiv.apply_symm_apply]
    rfl
  -- Pointwise formulas for the varying-base map μ.
  have hMuC : ∀ (k : ℕ) (a : ↥(A.obj (op V))),
      TauCeti.PolynomialResolution.map
        (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra)
        (C := @CommAlgCat.of (A'.obj (op U)) _ (B'.obj (op U)) _ (φ'.app (op U)).hom.toAlgebra)
        α β (k + 1) (MvPolynomial.C a) =
        MvPolynomial.C (α a) := by
    intro k a
    simp [TauCeti.PolynomialResolution.map_stage_succ]
  have hMuX : ∀ (k : ℕ) (s : TauCeti.PolynomialResolution.stage (A.obj (op V))
      (@CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra) k),
      TauCeti.PolynomialResolution.map
        (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra)
        (C := @CommAlgCat.of (A'.obj (op U)) _ (B'.obj (op U)) _ (φ'.app (op U)).hom.toAlgebra)
        α β (k + 1) (MvPolynomial.X s) =
        MvPolynomial.X (TauCeti.PolynomialResolution.map
        (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra)
        (C := @CommAlgCat.of (A'.obj (op U)) _ (B'.obj (op U)) _ (φ'.app (op U)).hom.toAlgebra)
        α β k s) := by
    intro k s
    simp [TauCeti.PolynomialResolution.map_stage_succ]
  -- Literal stage identifications (indices 1 and 2) as renames.
  have he1 : PresheafPolynomial.stageEquiv φ (op V) 1 =
      (MvPolynomial.renameEquiv (A.obj (op V)) (PresheafPolynomial.stageEquiv φ (op V) 0).toEquiv).toRingEquiv :=
    rfl
  have he2 : PresheafPolynomial.stageEquiv φ (op V) 2 =
      (MvPolynomial.renameEquiv (A.obj (op V)) (PresheafPolynomial.stageEquiv φ (op V) 1).toEquiv).toRingEquiv :=
    rfl
  have he1' : PresheafPolynomial.stageEquiv φ' (op U) 1 =
      (MvPolynomial.renameEquiv (A'.obj (op U)) (PresheafPolynomial.stageEquiv φ' (op U) 0).toEquiv).toRingEquiv :=
    rfl
  have he2' : PresheafPolynomial.stageEquiv φ' (op U) 2 =
      (MvPolynomial.renameEquiv (A'.obj (op U)) (PresheafPolynomial.stageEquiv φ' (op U) 1).toEquiv).toRingEquiv :=
    rfl
  -- Pointwise computations of the literal stage maps on coefficients.
  have he1C : ∀ (a : ↥(A.obj (op V))),
      PresheafPolynomial.stageEquiv φ (op V) 1 (MvPolynomial.C a) = MvPolynomial.C a := by
    intro a
    rw [he1]
    simp
    erw [MvPolynomial.rename_C]
  have he2C : ∀ (a : ↥(A.obj (op V))),
      PresheafPolynomial.stageEquiv φ (op V) 2 (MvPolynomial.C a) = MvPolynomial.C a := by
    intro a
    rw [he2]
    simp
    erw [MvPolynomial.rename_C]
  have he1C' : ∀ (a' : ↥(A'.obj (op U))),
      PresheafPolynomial.stageEquiv φ' (op U) 1 (MvPolynomial.C a') = MvPolynomial.C a' := by
    intro a'
    rw [he1']
    simp
    erw [MvPolynomial.rename_C]
  have he2C' : ∀ (a' : ↥(A'.obj (op U))),
      PresheafPolynomial.stageEquiv φ' (op U) 2 (MvPolynomial.C a') = MvPolynomial.C a' := by
    intro a'
    rw [he2']
    simp
    erw [MvPolynomial.rename_C]
  have he1symmC : ∀ (a' : ↥(A'.obj (op U))),
      (PresheafPolynomial.stageEquiv φ' (op U) 1).symm (MvPolynomial.C a') = MvPolynomial.C a' := by
    intro a'
    rw [← he1C' a']
    exact RingEquiv.symm_apply_apply _ _
  have he2symmC : ∀ (a' : ↥(A'.obj (op U))),
      (PresheafPolynomial.stageEquiv φ' (op U) 2).symm (MvPolynomial.C a') = MvPolynomial.C a' := by
    intro a'
    rw [← he2C' a']
    exact RingEquiv.symm_apply_apply _ _
  -- Structure maps of stage-one objects are coefficient inclusion.
  have he1X : ∀ (s : ↥(B.obj (op V))),
      PresheafPolynomial.stageEquiv φ (op V) 1 (MvPolynomial.X s) = MvPolynomial.X s := by
    intro s
    show (MvPolynomial.renameEquiv (A.obj (op V)) (PresheafPolynomial.stageEquiv φ (op V) 0).toEquiv).toRingEquiv (MvPolynomial.X s) = _
    simp
    erw [MvPolynomial.rename_X]
    rfl
  have he2X : ∀ (s : MvPolynomial (B.obj (op V)) (A.obj (op V))),
      PresheafPolynomial.stageEquiv φ (op V) 2 (MvPolynomial.X s) =
        MvPolynomial.X (PresheafPolynomial.stageEquiv φ (op V) 1 s) := by
    intro s
    show (MvPolynomial.renameEquiv (A.obj (op V)) (PresheafPolynomial.stageEquiv φ (op V) 1).toEquiv).toRingEquiv (MvPolynomial.X s) = _
    simp
    erw [MvPolynomial.rename_X]
  have he1X' : ∀ (s : ↥(B'.obj (op U))),
      PresheafPolynomial.stageEquiv φ' (op U) 1 (MvPolynomial.X s) = MvPolynomial.X s := by
    intro s
    show (MvPolynomial.renameEquiv (A'.obj (op U)) (PresheafPolynomial.stageEquiv φ' (op U) 0).toEquiv).toRingEquiv (MvPolynomial.X s) = _
    simp
    erw [MvPolynomial.rename_X]
    rfl
  have he2X' : ∀ (s : MvPolynomial (B'.obj (op U)) (A'.obj (op U))),
      PresheafPolynomial.stageEquiv φ' (op U) 2 (MvPolynomial.X s) =
        MvPolynomial.X (PresheafPolynomial.stageEquiv φ' (op U) 1 s) := by
    intro s
    show (MvPolynomial.renameEquiv (A'.obj (op U)) (PresheafPolynomial.stageEquiv φ' (op U) 1).toEquiv).toRingEquiv (MvPolynomial.X s) = _
    simp
    erw [MvPolynomial.rename_X]
  have he1symmX' : ∀ (s : ↥(B'.obj (op U))),
      (PresheafPolynomial.stageEquiv φ' (op U) 1).symm (MvPolynomial.X s) =
        MvPolynomial.X s := by
    intro s
    show (MvPolynomial.renameEquiv (A'.obj (op U)) (PresheafPolynomial.stageEquiv φ' (op U) 0).toEquiv).toRingEquiv.symm (MvPolynomial.X s) = _
    simp
    rfl
  have he2symmX' : ∀ (t : MvPolynomial (B'.obj (op U)) (A'.obj (op U))),
      (PresheafPolynomial.stageEquiv φ' (op U) 2).symm (MvPolynomial.X t) =
        MvPolynomial.X ((PresheafPolynomial.stageEquiv φ' (op U) 1).symm t) := by
    intro t
    show (MvPolynomial.renameEquiv (A'.obj (op U)) (PresheafPolynomial.stageEquiv φ' (op U) 1).toEquiv).toRingEquiv.symm (MvPolynomial.X t) = _
    simp
  have hStruct : ∀ (a : ↥(A.obj (op V))),
      ((((PolyG A).resolutionStage 1).obj (Under.mk φ)).hom.app (op V)) a = MvPolynomial.C a :=
    fun a => rfl
  have hStruct' : ∀ (a' : ↥(A'.obj (op U))),
      ((((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad.resolutionStage 1).obj (Under.mk φ')).hom.app (op U)) a' = MvPolynomial.C a' :=
    fun a' => rfl
  -- Augmentation compatibility (needs `h`): β ∘ ε = ε' ∘ (e'_1).symm ∘ μ_1 ∘ e_1 pointwise.
  have hAug : ∀ (s : MvPolynomial (B.obj (op V)) (A.obj (op V))),
      β (((PolyG A).ε.app (Under.mk φ)).right.app (op V) s) =
        (((Adjunction.adjunctionOfEquivLeft (homEquiv A') (homEquiv_natural A')).toComonad.ε.app (Under.mk φ')).right.app (op U))
          ((PresheafPolynomial.stageEquiv φ' (op U) 1).symm
          (TauCeti.PolynomialResolution.map
            (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra)
            (C := @CommAlgCat.of (A'.obj (op U)) _ (B'.obj (op U)) _ (φ'.app (op U)).hom.toAlgebra)
            α β 1 (PresheafPolynomial.stageEquiv φ (op V) 1 s))) := by
    intro s
    induction s using MvPolynomial.induction_on with
    | C a =>
      erw [hGepsC, he1C, hMuC, he1symmC, hGepsC']
      exact (DFunLike.congr_fun h a).symm
    | add p q ihp ihq =>
      erw [map_add, map_add, map_add, map_add, map_add, map_add, ihp, ihq]
    | mul_X p n ihp =>
      erw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
      erw [ihp]
      erw [hGepsX, he1X, hMuX, TauCeti.PolynomialResolution.map_stage_zero, he1symmX', hGepsX']

  dsimp only
  intro d i x
  -- Apply `e'` to both sides to reduce to `TauCeti.PolynomialResolution` at stage `d+2`.
  apply_fun (PresheafPolynomial.stageEquiv φ' (op U) (d + 2))
  -- The left side becomes `map (e (σ x))`; rewrite the two faces/degeneracies.
  have hdeg := TauCeti.PolynomialResolution.map_degeneracy α β
    (B := @CommAlgCat.of (A.obj (op V)) _ (B.obj (op V)) _ (φ.app (op V)).hom.toAlgebra)
    (C := @CommAlgCat.of (A'.obj (op U)) _ (B'.obj (op U)) _ (φ'.app (op U)).hom.toAlgebra)
    d i
  simp only [RingEquiv.apply_symm_apply]
  rw [hAugLeftMap, hAugLeftMap']
  erw [presheafPolynomialStageEquiv_degen φ d i x]
  erw [presheafPolynomialStageEquiv_degen φ' d i
    ((PresheafPolynomial.stageEquiv φ' (op U) (d + 1)).symm
      (TauCeti.PolynomialResolution.map α β (d + 1)
        (PresheafPolynomial.stageEquiv φ (op V) (d + 1) x)))]
  simp only [RingEquiv.apply_symm_apply]
  exact RingHom.congr_fun hdeg (PresheafPolynomial.stageEquiv φ (op V) (d + 1) x)


/-- The varying-base polynomial resolution map of evaluated rings commutes with the
simplicial operators of the presheaf polynomial resolution stages. -/
@[blueprint "presheaf_polynomial_map_simplicial"]
theorem presheafPolynomialStageMap_simplicial {C D : Type w} [SmallCategory C] [SmallCategory D]
    {A B : Cᵒᵖ ⥤ CommRingCat.{w}} {A' B' : Dᵒᵖ ⥤ CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') {V : C} {U : D}
    (α : A.obj (op V) →+* A'.obj (op U)) (β : B.obj (op V) →+* B'.obj (op U))
    (h : (φ'.app (op U)).hom.comp α = β.comp (φ.app (op V)).hom)
    {m n : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (x : ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategory.mk n))).left.right.obj (op V)) :
    (PresheafPolynomial.stageEquiv φ' (op U) (m + 1)).symm
        (TauCeti.PolynomialResolution.map α β (m + 1)
          (PresheafPolynomial.stageEquiv φ (op V) (m + 1)
            (((presheafCotangentAugmentedStages φ).map θ.op).left.right.app (op V) x))) =
      ((presheafCotangentAugmentedStages φ').map θ.op).left.right.app (op U)
        ((PresheafPolynomial.stageEquiv φ' (op U) (n + 1)).symm
          (TauCeti.PolynomialResolution.map α β (n + 1)
            (PresheafPolynomial.stageEquiv φ (op V) (n + 1) x))) := by
  have hFace := presheafPolynomialStageMapAuxFace φ φ' α β h
  have hDegen := presheafPolynomialStageMapAuxDegen φ φ' α β h
  dsimp only at hDegen
  have hAll : ∀ {a b : SimplexCategoryGenRel} (f : a ⟶ b)
      (y : ((presheafCotangentAugmentedStages φ).obj (op (SimplexCategoryGenRel.toSimplexCategory.obj b))).left.right.obj (op V)),
      (PresheafPolynomial.stageEquiv φ' (op U) (a.len + 1)).symm
          (TauCeti.PolynomialResolution.map α β (a.len + 1)
            (PresheafPolynomial.stageEquiv φ (op V) (a.len + 1)
              (((presheafCotangentAugmentedStages φ).map (SimplexCategoryGenRel.toSimplexCategory.map f).op).left.right.app (op V) y))) =
        ((presheafCotangentAugmentedStages φ').map (SimplexCategoryGenRel.toSimplexCategory.map f).op).left.right.app (op U)
          ((PresheafPolynomial.stageEquiv φ' (op U) (b.len + 1)).symm
            (TauCeti.PolynomialResolution.map α β (b.len + 1)
              (PresheafPolynomial.stageEquiv φ (op V) (b.len + 1) y))) := by
    intro a b f
    induction f using SimplexCategoryGenRel.hom_induction with
    | id =>
      intro y
      simp
      erw [RingHom.id_apply]
    | comp_δ u i ih =>
      intro y
      rw [Functor.map_comp, CategoryTheory.op_comp, SimplexCategoryGenRel.toSimplexCategory_map_δ, Functor.map_comp, Functor.map_comp]
      simp only [CategoryTheory.Over.comp_left, CategoryTheory.Under.comp_right, NatTrans.comp_app, CategoryTheory.comp_apply]
      rw [ih]
      erw [hFace]
      rfl
    | comp_σ u i ih =>
      intro y
      rw [Functor.map_comp, CategoryTheory.op_comp, SimplexCategoryGenRel.toSimplexCategory_map_σ, Functor.map_comp, Functor.map_comp]
      simp only [CategoryTheory.Over.comp_left, CategoryTheory.Under.comp_right, NatTrans.comp_app, CategoryTheory.comp_apply]
      rw [ih]
      erw [hDegen]
      rfl
  have hf := hAll (SimplexCategoryGenRel.fromSimplexCategory.map θ) x
  rwa [SimplexCategoryGenRel.toSimplexCategory_map_fromSimplexCategory_map] at hf
end HodgeAtoms.Stack
