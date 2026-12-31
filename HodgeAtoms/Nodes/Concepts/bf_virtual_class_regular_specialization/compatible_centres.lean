module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.compatible_chart_cover
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.AffineFamilies

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Compatible affine étale charts of the ambient stacks induce étale
charts of the two closed centres with the extended ideal on top sections. -/
theorem regularSpecialization_compatibleCentres {B : Scheme.{0}} {Y' Y Z : StackOver B}
    (i : StackOver.Hom Y' Y) (g : StackOver.Hom Z Y)
    (hi : IsClosedImmersion i.left)
    (hw : IsClosedImmersion (StackOver.twoFibreProductFst g i).left)
    {T₀ T : Scheme.{0}} [IsAffine T₀] [IsAffine T]
    {t₀ : StackInGroupoids.Hom (schemeStack T₀) Y.X}
    {t : StackInGroupoids.Hom (schemeStack T) Z.X}
    (ht₀ : IsRepresentableWith (HoldsViaSome @Etale) t₀)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (r : T ⟶ T₀) (er : @Iso _ Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r).vcomp t₀) (t.vcomp g.left)) :
    ∃ (U₀ U : Scheme.{0}) (k₀ : U₀ ⟶ T₀) (k : U ⟶ T)
      (_ : AlgebraicGeometry.IsClosedImmersion k₀) (_ : AlgebraicGeometry.IsClosedImmersion k)
      (j₀ : StackInGroupoids.Hom (schemeStack U₀) Y'.X)
      (j : StackInGroupoids.Hom (schemeStack U) (StackOver.twoFibreProduct g i).X)
      (h : U ⟶ U₀),
      IsTwoCartesian j₀ (schemeStackMap k₀) i.left t₀ ∧
      IsTwoCartesian j (schemeStackMap k) (StackOver.twoFibreProductFst g i).left t ∧
      IsRepresentableWith (HoldsViaSome @Etale) j₀ ∧ IsRepresentableWith (HoldsViaSome @Etale) j ∧
      IsPullback k h r k₀ ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        ((schemeStackMap h).vcomp j₀) (j.vcomp (StackOver.twoFibreProductSnd g i).left)) ∧
      k.ker.ideal ⟨⊤, isAffineOpen_top T⟩ =
        (k₀.ker.ideal ⟨⊤, isAffineOpen_top T₀⟩).map r.appTop.hom := by
  obtain ⟨U₀, k₀, j₀, hk₀, hj₀⟩ := exists_scheme_closed_chart i.left hi t₀
  obtain ⟨U, k, j, hk, hj⟩ := exists_scheme_closed_chart (StackOver.twoFibreProductFst g i).left hw t
  have pb : IsTwoCartesian (StackOver.twoFibreProductSnd g i).left
      (StackOver.twoFibreProductFst g i).left i.left g.left :=
    isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian g.left i.left)
  obtain ⟨h, sq, eh⟩ := exists_closedChart_centreComparison hi pb hj₀ hj r er.symm
  refine ⟨U₀, U, k₀, k, hk₀, hk, j₀, j, h, hj₀, hj,
    isRepresentableWith_fst_of_isTwoCartesian hj₀ ht₀,
    isRepresentableWith_fst_of_isTwoCartesian hj ht, sq, eh, ?_⟩
  rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback k₀ sq, Stacks.Hilbert.comap_ideal_top]
end HodgeAtoms.Stack
