module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Deformation.AlgebraExtension.ExtClass
public import StacksFrontier.Algebra.Homology.DoubleProjectionSign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.two_term_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.smooth_pushout

public section

open CategoryTheory Limits HomologicalComplex
open Stacks.AlgebraicGeometry.RingedSpaceThickening
open Stacks.Deformation Stacks.Deformation.AlgebraExtension
open Stacks.SheafOfModules (presentation presentationConormalSequence)

namespace HodgeAtoms.Stack

universe u v w

/-- The cone convention of the conormal class cancels the sign in the chain boundary. -/
theorem conormalExtClass_eq_boundary
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {I P : C} (t : I ⟶ P) {S : ShortComplex C} (hS : S.ShortExact)
    (ξ : I ⟶ S.X₁) (b : P ⟶ S.X₂) (hb : t ≫ b = ξ ≫ S.f)
    (q : P ⟶ S.X₃) (hq : b ≫ S.g = q) (h : t ≫ q = 0) :
    (NaiveCotangentTwoTerm.ofDoubleNegOne t).conormalExtClass _ ξ =
      DerivedCategory.Q.map
        (mkHomFromDouble (f := t) (hi₀₁ := Stacks.ComplexShape.upIntRelNegOneZero)
          (by decide : (-1 : ℤ) ≠ 0)
          (0 : I ⟶ ((single C (ComplexShape.up ℤ) 0).obj S.X₃).X (-1))
          (q ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 S.X₃).inv)
          (by rw [zero_comp, ← Category.assoc, h, zero_comp])
          (fun k _ => by rw [single_obj_d, comp_zero])) ≫ hS.singleδ := by
  subst q
  have hδ := affineObstruction_twoTerm_boundary t hS (-ξ) b
    (by rw [Preadditive.neg_comp, hb, neg_add_cancel])
  refine Eq.trans ?_ hδ.symm
  rw [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]
  apply neg_eq_iff_eq_neg.mp
  refine (Stacks.CochainComplex.Q_map_doubleToSingleNegOne_comp_shiftIso_inv t ξ).symm.trans ?_
  rw [← Category.assoc]
  change _ = (DerivedCategory.Q.map _ ≫
    DerivedCategory.Q.map ((single C (ComplexShape.up ℤ) (-1)).map ξ)) ≫ _
  rw [← Functor.map_comp]
  congr 2
  apply to_single_hom_ext
  simp [Stacks.CochainComplex.doubleToSingleNegOne, mkHomToSingle_f, single_map_f_self]

/-- The class of an algebra extension computed on a lifted presentation is the
boundary of the differentials quotient in the pushout along the conormal map. -/
theorem algebraExtension_boundary_of_presentation
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] [HasWeakSheafify J CommRingCat.{u}]
    [J.WEqualsLocallyBijective CommRingCat.{u}] [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {A O : Sheaf J CommRingCat.{u}} {a : A ⟶ O}
    [HasDerivedCategory.{w} (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O))]
    {M : SheafOfModules.{u} (Stacks.Sheaves.Differentials.underlyingRingSheaf O)}
    {E : Cᵒᵖ ⥤ Type u} {α : E ⟶ Stacks.Sites.FreeAlgebra.underlyingPresheaf J O}
    [Presheaf.IsLocallySurjective J (presentation J A O a E α).hom]
    {P : AlgebraExtension a M} (β : GeneratorLift α P)
    (hz : kernel.ι (presentationConormalSequence.{u,u,u,u} J A O a E α).f ≫
      β.conormalHom = 0) :
    let T := presentationConormalSequence.{u,u,u,u} J A O a E α
    ∃ (X : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O))
      (i : tensorModule M ⟶ X) (b : T.X₂ ⟶ X) (p : X ⟶ T.X₃) (h₀ : i ≫ p = 0)
      (hs : (ShortComplex.mk i p h₀).ShortExact),
      IsPushout T.f β.conormalHom b i ∧ b ≫ p = T.g ∧
      (presentationTwoTermIso a E α).hom ≫ P.extClass =
        DerivedCategory.Q.map
          (mkHomFromDouble (f := T.f) (hi₀₁ := Stacks.ComplexShape.upIntRelNegOneZero)
            (by decide : (-1 : ℤ) ≠ 0)
            (0 : T.X₁ ⟶ ((single _ (ComplexShape.up ℤ) 0).obj T.X₃).X (-1))
            (T.g ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 T.X₃).inv)
            (by rw [zero_comp, ← Category.assoc, T.zero, zero_comp])
            (fun k _ => by rw [single_obj_d, comp_zero])) ≫ hs.singleδ := by
  intro T
  have he : T.Exact := Stacks.Sites.Conormal.conormalSequence_exact _ _ _ _ _ _
  have : Epi T.g := Stacks.Sites.Conormal.conormalSequence_epi _ _ _ _ _ _
  obtain ⟨X,i,b,p,h₀,hs,hb,ht,H⟩ :=
    smoothExtension_image_pushout T.f T.g T.zero he β.conormalHom hz
  refine ⟨X,i,b,p,h₀,hs,H,hb,?_⟩
  rw [extClass_eq_of_lift β, liftClass, Iso.hom_inv_id_assoc]
  exact conormalExtClass_eq_boundary T.f hs β.conormalHom b ht T.g hb T.zero

end HodgeAtoms.Stack
