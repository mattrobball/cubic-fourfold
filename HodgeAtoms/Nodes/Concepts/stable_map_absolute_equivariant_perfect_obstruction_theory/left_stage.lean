module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_map_simplicial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv.api

public noncomputable section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
open PresheafPolynomial
universe w
set_option backward.isDefEq.respectTransparency false

/-- Evaluation of a polynomial resolution map at a site object agrees with mapping
the variables by the evaluated augmentation change. -/
@[blueprint "HodgeAtoms.Stack.towerStageEquiv_naturality"]
theorem towerStageEquiv_naturality {D : Type w} [SmallCategory D]
    {A P R : Dᵒᵖ ⥤ CommRingCat.{w}} (a : A ⟶ P) (b : P ⟶ R) (U : D) (n : ℕ) :
    let f : Under.mk a ⟶ Under.mk (a ≫ b) := Under.homMk b rfl
    let i := op (SimplexCategory.mk n)
    ∀ x : (((resolution A).obj (Under.mk a)).left.obj i).right.obj (op U),
      stageEquiv (a ≫ b) (op U) (n + 1)
          (((((resolution A).map f).left.app i).right.app (op U)) x) =
        TauCeti.PolynomialResolution.map (RingHom.id (A.obj (op U))) (b.app (op U)).hom (n + 1)
          (stageEquiv a (op U) (n + 1) x) := by
  let adj := Adjunction.adjunctionOfEquivLeft (homEquiv A) (homEquiv_natural A)
  let G := adj.toComonad
  have hx {X Y : Under A} (v : X ⟶ Y) (x : X.right.obj (op U)) :
      (G.map v).right.app (op U) (MvPolynomial.X x) =
        MvPolynomial.X (v.right.app (op U) x) := by
    let X₀ := (forgetFunctor A).obj X
    let Y₀ := (forgetFunctor A).obj Y
    let m := (forgetFunctor A).map v ≫ homEquiv A Y₀ (freeObj A Y₀) (𝟙 _)
    have he := (homEquiv A X₀ (freeObj A Y₀)).apply_symm_apply m
    exact congrArg (fun p : X₀ ⟶ (forgetFunctor A).obj (freeObj A Y₀) => p.app (op U) x) he
  induction n with
  | zero =>
    intro f i
    let v := ((resolution A).map f).left.app i
    let α := (stageEquiv (a ≫ b) (op U) (i.unop.len + 1)).toRingHom.comp
      (v.right.app (op U)).hom
    let β := (TauCeti.PolynomialResolution.map
      (B := @CommAlgCat.of (A.obj (op U)) _ (P.obj (op U)) _ (a.app (op U)).hom.toAlgebra)
      (C := @CommAlgCat.of (A.obj (op U)) _ (R.obj (op U)) _ ((a ≫ b).app (op U)).hom.toAlgebra)
      (RingHom.id (A.obj (op U))) (b.app (op U)).hom (i.unop.len + 1)).comp
      (stageEquiv a (op U) (i.unop.len + 1)).toRingHom
    suffices α = β from fun x => RingHom.congr_fun this x
    apply MvPolynomial.ringHom_ext
    · intro r
      have hw := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (NatTrans.congr_app (Under.w v) (op U))) r
      change (v.right.app (op U)).hom (MvPolynomial.C r) = MvPolynomial.C r at hw
      let k := i.unop.len
      let τ := TauCeti.PolynomialResolution.map
        (B := @CommAlgCat.of (A.obj (op U)) _ (P.obj (op U)) _ (a.app (op U)).hom.toAlgebra)
        (C := @CommAlgCat.of (A.obj (op U)) _ (R.obj (op U)) _ ((a ≫ b).app (op U)).hom.toAlgebra)
        (RingHom.id (A.obj (op U))) (b.app (op U)).hom
      refine (congrArg (stageEquiv (a ≫ b) (op U) (k+1)) hw).trans ?_
      refine (presheafPolynomialStageMapAuxC' (a ≫ b) U k r).trans ?_
      refine Eq.symm ((congrArg (τ (k+1)) (presheafPolynomialStageMapAuxC' a U k r)).trans ?_)
      unfold τ
      rw [TauCeti.PolynomialResolution.map_stage_succ, RingHom.comp_apply]
      change MvPolynomial.map (RingHom.id _) (MvPolynomial.rename (τ k) (MvPolynomial.C r)) = _
      rw [MvPolynomial.rename_C, MvPolynomial.map_C]
      rfl
    · intro x
      have hu := hx ((G.resolutionStage i.unop.len).map f) x
      change (v.right.app (op U)).hom (MvPolynomial.X x) =
        MvPolynomial.X ((((G.resolutionStage i.unop.len).map f).right.app (op U)) x) at hu
      let k := i.unop.len
      let τ := TauCeti.PolynomialResolution.map
        (B := @CommAlgCat.of (A.obj (op U)) _ (P.obj (op U)) _ (a.app (op U)).hom.toAlgebra)
        (C := @CommAlgCat.of (A.obj (op U)) _ (R.obj (op U)) _ ((a ≫ b).app (op U)).hom.toAlgebra)
        (RingHom.id (A.obj (op U))) (b.app (op U)).hom
      refine (congrArg (stageEquiv (a ≫ b) (op U) (k+1)) hu).trans ?_
      refine (stageEquiv_one_X (a ≫ b) (op U) _).trans ?_
      refine Eq.symm ((congrArg (τ 1) (stageEquiv_one_X a (op U) x)).trans ?_)
      unfold τ
      rw [TauCeti.PolynomialResolution.map_stage_succ, RingHom.comp_apply]
      change MvPolynomial.map (RingHom.id _) (MvPolynomial.rename (τ 0) (MvPolynomial.X x)) = _
      rw [MvPolynomial.rename_X, MvPolynomial.map_X]
      unfold τ
      rw [TauCeti.PolynomialResolution.map_stage_zero]
      rfl
  | succ n ih =>
    intro f i
    let v := ((resolution A).map f).left.app i
    let α := (stageEquiv (a ≫ b) (op U) (i.unop.len + 1)).toRingHom.comp
      (v.right.app (op U)).hom
    let β := (TauCeti.PolynomialResolution.map
      (B := @CommAlgCat.of (A.obj (op U)) _ (P.obj (op U)) _ (a.app (op U)).hom.toAlgebra)
      (C := @CommAlgCat.of (A.obj (op U)) _ (R.obj (op U)) _ ((a ≫ b).app (op U)).hom.toAlgebra)
      (RingHom.id (A.obj (op U))) (b.app (op U)).hom (i.unop.len + 1)).comp
      (stageEquiv a (op U) (i.unop.len + 1)).toRingHom
    suffices α = β from fun x => RingHom.congr_fun this x
    apply MvPolynomial.ringHom_ext
    · intro r
      have hw := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        (NatTrans.congr_app (Under.w v) (op U))) r
      change (v.right.app (op U)).hom (MvPolynomial.C r) = MvPolynomial.C r at hw
      let k := i.unop.len
      let τ := TauCeti.PolynomialResolution.map
        (B := @CommAlgCat.of (A.obj (op U)) _ (P.obj (op U)) _ (a.app (op U)).hom.toAlgebra)
        (C := @CommAlgCat.of (A.obj (op U)) _ (R.obj (op U)) _ ((a ≫ b).app (op U)).hom.toAlgebra)
        (RingHom.id (A.obj (op U))) (b.app (op U)).hom
      refine (congrArg (stageEquiv (a ≫ b) (op U) (k+1)) hw).trans ?_
      refine (presheafPolynomialStageMapAuxC' (a ≫ b) U k r).trans ?_
      refine Eq.symm ((congrArg (τ (k+1)) (presheafPolynomialStageMapAuxC' a U k r)).trans ?_)
      unfold τ
      rw [TauCeti.PolynomialResolution.map_stage_succ, RingHom.comp_apply]
      change MvPolynomial.map (RingHom.id _) (MvPolynomial.rename (τ k) (MvPolynomial.C r)) = _
      rw [MvPolynomial.rename_C, MvPolynomial.map_C]
      rfl
    · intro x
      have hu := hx ((G.resolutionStage i.unop.len).map f) x
      change (v.right.app (op U)).hom (MvPolynomial.X x) =
        MvPolynomial.X ((((G.resolutionStage i.unop.len).map f).right.app (op U)) x) at hu
      let k := i.unop.len
      let τ := TauCeti.PolynomialResolution.map
        (B := @CommAlgCat.of (A.obj (op U)) _ (P.obj (op U)) _ (a.app (op U)).hom.toAlgebra)
        (C := @CommAlgCat.of (A.obj (op U)) _ (R.obj (op U)) _ ((a ≫ b).app (op U)).hom.toAlgebra)
        (RingHom.id (A.obj (op U))) (b.app (op U)).hom
      refine (congrArg (stageEquiv (a ≫ b) (op U) (k+1)) hu).trans ?_
      refine (stageEquiv_succ_X (a ≫ b) (op U) n _).trans ?_
      refine Eq.symm ((congrArg (τ (n+2)) (stageEquiv_succ_X a (op U) n x)).trans ?_)
      unfold τ
      rw [TauCeti.PolynomialResolution.map_stage_succ, RingHom.comp_apply]
      change MvPolynomial.map (RingHom.id _) (MvPolynomial.rename (τ (n+1))
        (MvPolynomial.X (stageEquiv a (op U) (n+1) x))) = _
      rw [MvPolynomial.rename_X, MvPolynomial.map_X]
      exact congrArg MvPolynomial.X (ih x).symm
end HodgeAtoms.Stack
