module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.pullback_open_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.cells
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- Pull an open part of a stack centre back to the subscheme defined by its ideal on a chart. -/
theorem qrrCoverNodeOpen {N C S : StackInGroupoids.{0}} {X Z : Scheme.{0}}
    (i : StackInGroupoids.Hom N C) (a : StackInGroupoids.Hom (schemeStack X) C)
    (j : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion j]
    (q : StackInGroupoids.Hom (schemeStack Z) N)
    (sq : IsTwoCartesian q (schemeStackMap j) i a)
    (J : X.IdealSheafData) (hJ : j.ker = J)
    (σ : StackInGroupoids.Hom S N)
    (ho : representableOpenImmersion N.toSchPseudofunctor S.toSchPseudofunctor σ)
    (d : StackInGroupoids.Hom S C)
    (e : @Iso (S.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (σ.vcomp i) d) :
    ∃ (W : Scheme.{0}) (k : W ⟶ J.subscheme) (_ : IsOpenImmersion k)
      (r : StackInGroupoids.Hom (schemeStack W) S),
      IsTwoCartesian r (schemeStackMap (k ≫ J.subschemeι)) d a := by
  obtain ⟨W, l, φ, hl, hφ, ⟨el⟩, -⟩ := representableOpenImmersion_pullback_representation q σ ho
  have h₀ := isTwoCartesian_vcomp_fiberwiseEquiv hφ (stackTwoFibreProductCartesianCell σ q).1
  let r := φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{1, 0} σ q)
  have h₁ : IsTwoCartesian r (schemeStackMap l) σ q :=
    isTwoCartesian_swap (isTwoCartesian_of_iso_top_bot el (Iso.refl _) (isTwoCartesian_swap h₀))
  have he : J.subschemeι.ker = j.ker := J.ker_subschemeι.trans hJ.symm
  let g := AlgebraicGeometry.IsClosedImmersion.lift J.subschemeι j he.le
  have : IsIso g := AlgebraicGeometry.IsClosedImmersion.isIso_lift _ _ he
  refine ⟨W, l ≫ g, inferInstance, r, ?_⟩
  rw [Category.assoc, show g ≫ J.subschemeι = j from
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ he.le, schemeStackMap_comp_eq]
  exact isTwoCartesian_swap (isTwoCartesian_of_iso_bottom e
    (isTwoCartesian_swap (isTwoCartesian_paste_top h₁ sq)))

end HodgeAtoms
