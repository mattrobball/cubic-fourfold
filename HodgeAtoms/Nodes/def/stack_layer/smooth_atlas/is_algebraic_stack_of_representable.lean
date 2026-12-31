module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.smooth_atlas_of_algebraic_space_smooth_surj
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- The source of a representable morphism to an algebraic stack is an algebraic stack:
pulling a smooth atlas of the target back along the morphism represents an algebraic space
mapping smoothly and surjectively to the source. -/
@[blueprint "def.stack_layer.smooth_atlas.is_algebraic_stack_of_representable"]
theorem isAlgebraicStack_of_representable {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Y)
    (hf : IsRepresentableWith (fun _ _ _ => True) f) (hY : IsAlgebraicStack Y) :
    IsAlgebraicStack X := by
  obtain ⟨A⟩ := hY.nonempty_smoothAtlas
  obtain ⟨R, -⟩ := hf.2.2 A.U A.map
  let e : StackInGroupoids.Hom
      (TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheaf
        ⟨R.space, R.isAlgebraicSpace.isSheaf⟩) (twoFibreProductStack f A.map) :=
    R.bicategoricalEquivalence.hom
  let fst : TauCeti.Stack.twoFiberProduct f A.map ⟶ X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f A.map
  have hfstSm : IsRepresentableWith (HoldsViaSome @Smooth) fst :=
    twoFibreProductFst_isRepresentableWith f A.map A.isSmooth
  have hfstSurj : IsRepresentableWith (HoldsViaSome @Surjective) fst :=
    twoFibreProductFst_isRepresentableWith f A.map A.isSurjective
  have he : TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheaf
        ⟨R.space, R.isAlgebraicSpace.isSheaf⟩)
      (Y := twoFibreProductStack f A.map) e := by
    refine (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mpr
      fun T => ?_
    exact CategoryTheory.Bicategory.Equivalence.isEquivalence_hom_app
      R.bicategoricalEquivalence ⟨op T⟩
  have hcSm : IsRepresentableWith (HoldsViaSome @Smooth) (e.vcomp fst) :=
    IsRepresentableWith.precomp_fiberwiseEquiv e he fst hfstSm
  have hcSurj : IsRepresentableWith (HoldsViaSome @Surjective) (e.vcomp fst) :=
    IsRepresentableWith.precomp_fiberwiseEquiv e he fst hfstSurj
  obtain ⟨V⟩ := smoothAtlas_of_algebraicSpace_smoothSurj R.isAlgebraicSpace
    (e.vcomp fst) hcSm hcSurj
  exact SmoothAtlas.isAlgebraicStack X V

end HodgeAtoms.Stack
