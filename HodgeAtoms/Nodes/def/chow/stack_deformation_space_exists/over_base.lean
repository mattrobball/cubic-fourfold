module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.deformation_space
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.charts
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.line_chart
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.total
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a closed immersion `w` of stacks over `B` with Deligne–Mumford target `Z` there are a stack
over `Z` and a morphism from it to the affine line over `B` which on every étale chart of `Z` are given
by the deformation to the normal cone of the pulled-back closed immersion. -/
theorem exists_deformation_over_base {B : Scheme.{u}} {W Z : StackOver B} (w : StackOver.Hom W Z)
    (hw : IsClosedImmersion w.left) (hZ : IsDeligneMumford Z.X) :
    ∃ (D : StackOver B) (π : StackOver.Hom D Z)
      (p : StackInGroupoids.Hom D.X (schemeStack 𝔸(PUnit.{u + 1}; B))),
      p.vcomp (schemeStackMap (𝔸(PUnit.{u + 1}; B) ↘ B)) = D.toBase ∧
      ∀ (T : Over B) (t : StackOver.Hom (schemeOverStack T) Z)
        (_ : IsRepresentableWith (HoldsViaSome @Etale) t.left)
        (U : Scheme.{u}) (i : U ⟶ T.left) [AlgebraicGeometry.IsClosedImmersion i]
        (j : StackInGroupoids.Hom (schemeStack U) W.X)
        (_ : IsTwoCartesian j (schemeStackMap i) w.left t.left),
        ∃ a : StackInGroupoids.Hom
            (schemeStack (Scheme.IdealSheafData.deformationSpace i.ker).left) D.X,
          IsTwoCartesian a (schemeStackMap ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
            (𝔸(PUnit.{u + 1}; T.left) ↘ T.left))) π.left t.left ∧
          a.vcomp p = schemeStackMap ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
            AffineSpace.map PUnit.{u + 1} T.hom) := by
  let l : 𝔸(PUnit.{u + 1}; B) ⟶ B := 𝔸(PUnit.{u + 1}; B) ↘ B
  let L : StackInGroupoids.{u} := twoFibreProductStack Z.toBase (schemeStackMap l)
  let p₁ : StackInGroupoids.Hom L Z.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} Z.toBase (schemeStackMap l)
  let p₂ : StackInGroupoids.Hom L (schemeStack 𝔸(PUnit.{u + 1}; B)) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} Z.toBase (schemeStackMap l)
  have hp : p₁.vcomp Z.toBase = p₂.vcomp (schemeStackMap l) := by
    obtain ⟨e⟩ := (stackTwoFibreProductCartesianCell_isTwoCartesian Z.toBase
      (schemeStackMap l)).twoCell
    exact hom_schemeStack_eq_of_iso e
  have hL : IsDeligneMumford L := dmStackFibreProduct_isDeligneMumford _ _ hZ
    (schemeStack_isDeligneMumford B) (schemeStack_isDeligneMumford _)
  obtain ⟨T, t, htE, htS⟩ := hZ.exists_etale_atlas
  obtain ⟨b, hb, -⟩ := schemeStackHom_representation (t.vcomp Z.toBase)
  obtain ⟨U, i, j, hi, sq⟩ := exists_scheme_closed_chart w.left hw t
  obtain ⟨τ, hτ, hτp⟩ := exists_baseChange_chart Z.toBase l b t hb (AffineSpace.isPullback_map b)
  have hτE := isRepresentableWith_fst_of_isTwoCartesian hτ htE
  have hτS := isRepresentableWith_fst_of_isTwoCartesian hτ htS
  obtain ⟨δ⟩ := hτ.twoCell
  obtain ⟨D, ν, a, ha⟩ := exists_deformation_total sq b p₁ p₂ τ hτE δ hτp
  have hD : (ν.vcomp p₁).vcomp Z.toBase = (ν.vcomp p₂).vcomp (schemeStackMap l) :=
    (vcomp_assoc_schemeStack ν p₁ Z.toBase).symm.trans
      ((congrArg (fun m : StackInGroupoids.Hom L (schemeStack B) => ν.vcomp m) hp).trans
        (vcomp_assoc_schemeStack ν p₂ (schemeStackMap l)))
  refine ⟨⟨D, (ν.vcomp p₂).vcomp (schemeStackMap l)⟩, Over.homMk (ν.vcomp p₁) hD, ν.vcomp p₂, rfl,
    fun T' t' ht' U' i' hi' j' sq' => ?_⟩
  have hb' : t'.left.vcomp Z.toBase = schemeStackMap T'.hom := Over.w t'
  obtain ⟨τ', hτ', hτp'⟩ := exists_baseChange_chart Z.toBase l T'.hom t'.left hb'
    (AffineSpace.isPullback_map T'.hom)
  have hτE' := isRepresentableWith_fst_of_isTwoCartesian hτ' ht'
  obtain ⟨δ'⟩ := hτ'.twoCell
  obtain ⟨a', ha', hap⟩ := exists_deformation_chart sq sq' b T'.hom hL p₁ p₂ τ hτE hτS δ hτp
    τ' hτE' δ' hτp' ha
  exact ⟨a', isTwoCartesian_swap (isTwoCartesian_paste_left (isTwoCartesian_swap hτ')
    (isTwoCartesian_swap ha') (schemeStackMap_comp_eq _ _) rfl), hap⟩

end HodgeAtoms.Stack
