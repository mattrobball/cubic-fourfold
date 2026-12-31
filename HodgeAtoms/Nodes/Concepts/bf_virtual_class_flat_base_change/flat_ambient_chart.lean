module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
public import HodgeAtoms.Nodes.def.stack_layer.representable_with.api
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.equivalence_representable
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a smooth representable ambient morphism `P ⟶ B` and a representable flat morphism
`B' ⟶ B`, there is an étale atlas `P₁ ⟶ B' ×_B P` which is flat over `P`; its induced
ambient map `P₁ ⟶ B'` is representable smooth, and its projection to `P` is represented by
a flat scheme morphism. -/
theorem exists_flatAmbientChart
    {B B' : StackInGroupoids.{u}} {P : Scheme.{u}}
    (toTarget : (schemeStack P).toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) toTarget)
    (i : StackInGroupoids.Hom B' B)
    (baseFlat : IsRepresentableWith (HoldsViaSome @Flat) i) :
    ∃ (P₁ : Scheme.{u}) (r : P₁ ⟶ P) (_ : Flat r)
      (aP : (schemeStack P₁).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} toTarget i)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) aP)
      (toTarget' : (schemeStack P₁).toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
      (_ : toTarget' = aP.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} toTarget i)),
      IsRepresentableWith (HoldsViaSome @Smooth) toTarget' := by
  obtain ⟨RP, hRP⟩ := baseFlat.2.2 P toTarget
  obtain ⟨π, hflat⟩ := (holdsViaSome_iff_exists _).mp hRP
  let r : π.U ⟶ P := yoneda.preimage (π.a ≫ RP.toBase)
  have hrflat : Flat r := hflat
  have hrmap : yoneda.map r = π.a ≫ RP.toBase := yoneda.map_preimage _
  let X0 : (schemeStack π.U).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} i toTarget :=
    (HodgeAtoms.Stack.ofPresheafHom π.a).vcomp RP.bicategoricalEquivalence.hom
  have hπet : IsRepresentableWith (HoldsViaSome @Etale)
      (HodgeAtoms.Stack.ofPresheafHom π.a) :=
    (HodgeAtoms.Stack.etalePresentation_representable π).1
  have hRPet : IsRepresentableWith (HoldsViaSome @Etale)
      RP.bicategoricalEquivalence.hom := by
    refine HodgeAtoms.Stack.isRepresentableWith_holdsViaSome_of_app_isEquivalence
      (fun S => inferInstance) (fun S => inferInstance)
      RP.bicategoricalEquivalence.hom ?_ _ (fun S => inferInstance)
    intro b
    exact CategoryTheory.Bicategory.Equivalence.isEquivalence_hom_app
      RP.bicategoricalEquivalence ⟨b⟩
  have hX0et : IsRepresentableWith (HoldsViaSome @Etale) X0 :=
    HodgeAtoms.Stack.compositionRepresentableEtale _ _ hπet hRPet
  have hX0smooth : IsRepresentableWith (HoldsViaSome @Smooth) X0 := by
    obtain ⟨hF, hG, h⟩ := hX0et
    refine ⟨hF, hG, fun S s => ?_⟩
    obtain ⟨RS, hRS⟩ := h S s
    obtain ⟨πs, hπs⟩ := (holdsViaSome_iff_exists _).mp hRS
    exact ⟨RS, (holdsViaSome_iff_exists _).mpr ⟨πs, inferInstance⟩⟩
  let aP : (schemeStack π.U).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} toTarget i :=
    X0.vcomp (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} i toTarget)
  have hswapet : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} i toTarget) :=
    HodgeAtoms.Stack.isRepresentableWith_swap_twoFiberProduct i toTarget
      (fun S => inferInstance)
  have haPet : IsRepresentableWith (HoldsViaSome @Etale) aP :=
    HodgeAtoms.Stack.compositionRepresentableEtale _ _ hX0et hswapet
  have haPsmooth : IsRepresentableWith (HoldsViaSome @Smooth) aP := by
    obtain ⟨hF, hG, h⟩ := haPet
    refine ⟨hF, hG, fun S s => ?_⟩
    obtain ⟨RS, hRS⟩ := h S s
    obtain ⟨πs, hπs⟩ := (holdsViaSome_iff_exists _).mp hRS
    exact ⟨RS, (holdsViaSome_iff_exists _).mpr ⟨πs, inferInstance⟩⟩
  let toTarget' : (schemeStack π.U).toSchPseudofunctor ⟶
      B'.toSchPseudofunctor :=
    aP.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} toTarget i)
  have hsndsmooth : IsRepresentableWith (HoldsViaSome @Smooth)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} toTarget i) :=
    HodgeAtoms.Stack.twoFibreProductSnd_isRepresentableWith toTarget i hsmooth
  have htargetsmooth : IsRepresentableWith (HoldsViaSome @Smooth) toTarget' :=
    HodgeAtoms.Stack.compositionRepresentableSmooth _ _ haPsmooth hsndsmooth
  exact ⟨π.U, r, hrflat, aP, haPet, toTarget', rfl, htargetsmooth⟩

end HodgeAtoms.Stack
