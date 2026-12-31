module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_conormal_homology
public import StacksFrontier.Cotangent.SheavesOfRings.SectionwiseCotangentSheafification
public import StacksFrontier.Cotangent.SheavesOfRings.CotangentComplex
public import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonChangeOfBase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv

public section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)

open Simplicial Stacks.CategoryTheory.Sheaf
open Stacks.CommAlgCat (standardTower standardResolution_obj_eq_standardTower)
open TauCeti.PolynomialResolution (stage)

open Stacks.Sites.FreeAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- In degree zero the comparison takes a formal variable to the same
variable in the sheaf of free algebras. -/
theorem traceKernel_resolution_zero
    (U : Cᵒᵖ) (x : B.obj.obj U)
    (h : stage (A.obj.obj U) (sectionsAlgebra τ φ U) 1 =
        standardTower.{w,w} (A.obj.obj U) (sectionsAlgebra τ φ U) 1) :
    (resolutionZeroIsoFreeAlgebra.{w,w,w} τ φ).hom.hom.app U
      ((sectionsResolutionComparison τ φ (op ⦋0⦌)).app U
        (eqToHom (standardResolution_obj_eq_standardTower.{w,w} _ (sectionsAlgebra τ φ U) 0).symm
          (eqToHom h (PresheafPolynomial.stageEquiv φ.hom U 1 (MvPolynomial.X x))))) =
      (freeAlgebraSheafVariable τ A (underlyingPresheaf τ B)).app U x := by
  have hx : PresheafPolynomial.stageEquiv φ.hom U 1 (MvPolynomial.X x) =
      MvPolynomial.X (R := A.obj.obj U) x := by
    exact MvPolynomial.rename_X (R := A.obj.obj U) (Equiv.refl _) x
  rw [hx, sectionsResolutionComparison_eq]
  have he := sectionsComonadLax_variable τ U (Under.mk φ) x
  have hv := freeAlgebraSheafVariable_comp_desc τ A _ (underlyingPresheaf τ B)
    (freeOnTarget τ φ).hom
    ((freeAlgebraSheafAdjunction τ A).unit.app ((forgetAlgebraSheaf τ A).obj (Under.mk φ))).hom
  apply (ConcreteCategory.bijective_of_isIso
    ((resolutionZeroIsoFreeAlgebra.{w,w,w} τ φ).inv.hom.app U)).injective
  let e := resolutionZeroIsoFreeAlgebra.{w,w,w} τ φ
  have hi (y : (resolutionTerm τ φ (op ⦋0⦌)).obj.obj U) :
      e.inv.hom.app U (e.hom.hom.app U y) = y :=
    congrArg (fun k => k.hom.app U y) e.hom_inv_id
  refine (hi _).trans ?_
  have ht {Y Z : Under A} (p : Y = Z) :
      eqToHom (congrArg (fun W : Under A => W.right.obj) p) =
        (eqToHom p).right.hom := by subst Z; rfl
  have hinv : e.inv.hom = (ofFreeAlgebra τ φ).hom ≫ (sectionsTowerTermIso τ φ 0).hom := by
    unfold sectionsTowerTermIso
    rw [eqToIso.hom, ht (standardResolution_obj.{w,w,w} τ φ 0).symm]
    rfl
  rw [hinv]
  refine congrArg (fun z => (sectionsTowerTermIso τ φ 0).hom.app U z) ?_
  let p := standardResolution_obj_eq_standardTower.{w,w} _ (sectionsAlgebra τ φ U) 0
  refine (congrArg (fun z => (towerComparison τ φ 1).app U z)
    (Stacks.CommAlgCat.eqToHom_eqToHom_apply p.symm p (eqToHom h (MvPolynomial.X x)))).trans ?_
  have hh : eqToHom h (MvPolynomial.X x) = MvPolynomial.X (R := A.obj.obj U) x := by rfl
  rw [hh]
  refine (iterateSectionsComonadLax_succ_apply τ φ U 0 (MvPolynomial.X x)).trans ?_
  refine (congrArg (fun z => ((sectionsComonadLax τ U).app (sheafTower τ φ 0)).hom z)
    (MvPolynomial.rename_X (⇑((Stacks.CategoryTheory.Functor.iterateLaxHom (sectionsComonadLax τ U) 0).app (Under.mk φ)).hom) x)).trans ?_
  exact he.trans (congrArg (fun k => k.app U x) hv).symm

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the polynomial comparisons with base change in degree
zero, for any polynomial map respecting the coefficients and variables. -/
theorem traceKernel_resolution_tower {D : Sheaf τ CommRingCat.{w}}
    (g : A ⟶ B) (f : B ⟶ D) (U : Cᵒᵖ)
    (q : MvPolynomial (D.obj.obj U) (A.obj.obj U) →+*
      (resolutionTerm τ (g ≫ f) (op ⦋0⦌)).obj.obj U)
    (r : MvPolynomial (D.obj.obj U) (B.obj.obj U) →+*
      (resolutionTerm τ f (op ⦋0⦌)).obj.obj U)
    (t : MvPolynomial (D.obj.obj U) (A.obj.obj U) →+*
      MvPolynomial (D.obj.obj U) (B.obj.obj U))
    (qc : ∀ a, q (MvPolynomial.C a) = (resolutionBase τ (g ≫ f) (op ⦋0⦌)).hom.app U a)
    (rc : ∀ b, r (MvPolynomial.C b) = (resolutionBase τ f (op ⦋0⦌)).hom.app U b)
    (qx : ∀ x, (resolutionZeroIsoFreeAlgebra.{w,w,w} τ (g ≫ f)).hom.hom.app U
      (q (MvPolynomial.X x)) = (freeAlgebraSheafVariable τ A (underlyingPresheaf τ D)).app U x)
    (rx : ∀ x, (resolutionZeroIsoFreeAlgebra.{w,w,w} τ f).hom.hom.app U
      (r (MvPolynomial.X x)) = (freeAlgebraSheafVariable τ B (underlyingPresheaf τ D)).app U x)
    (tc : ∀ a, t (MvPolynomial.C a) = MvPolynomial.C (g.hom.app U a))
    (tx : ∀ x, t (MvPolynomial.X x) = MvPolynomial.X x) :
    ∀ p, ((towerFunctorialitySquare.{w,w,w} τ g f).resolution (op ⦋0⦌)).hom.app U (q p) =
      r (t p) := by
  let F := towerFunctorialitySquare.{w,w,w} τ g f
  suffices ((F.resolution (op ⦋0⦌)).hom.app U).hom.comp q = r.comp t from
    fun p => DFunLike.congr_fun this p
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun x => ?_)
  · simp only [RingHom.comp_apply, qc, tc, rc]
    exact congrArg (fun k => k.hom.app U a) (F.resolution_base (op ⦋0⦌))
  · change (F.resolution (op ⦋0⦌)).hom.app U (q (MvPolynomial.X x)) = r (t (MvPolynomial.X x))
    rw [tx]
    apply (ConcreteCategory.bijective_of_isIso
      ((resolutionZeroIsoFreeAlgebra.{w,w,w} τ f).hom.hom.app U)).injective
    rw [rx]
    refine (congrArg (fun k => k.hom.app U (q (MvPolynomial.X x)))
      (towerFunctorialitySquare_resolution_zero_comp_resolutionZeroIsoFreeAlgebra τ g f)).trans ?_
    let m := Stacks.SheafOfModules.canonicalFreeAlgebraMapOfSquare τ A B D D g (𝟙 D)
    refine (congrArg (fun z => m.hom.app U z) (qx x)).trans ?_
    exact congrArg (fun k => k.app U x)
      (Stacks.SheafOfModules.freeAlgebraSheafVariable_comp_freeAlgebraMapOfSquare τ A B
        (underlyingPresheaf τ D) (underlyingPresheaf τ D) g (𝟙 _))

end HodgeAtoms.Stack
