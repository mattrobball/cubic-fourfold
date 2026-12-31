module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.comparison_iso
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
open TauCeti.Stack.twoFiberProduct in
/-- A flat curve pulled successively to a common prestable presentation and
the moduli stack has an invertible cotangent comparison for every atlas. -/
theorem forgettingPresentationProperties
    {T D B C : StackInGroupoids.{0}}
    (d : StackInGroupoids.Hom T D) (r : StackInGroupoids.Hom D B)
    (q : StackInGroupoids.Hom C B)
    (hT : IsDeligneMumford T) (hD : IsAlgebraicStack D)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (hd : IsRepresentableWith (fun _ _ _ => True) d)
    (hq : IsRepresentableWith (HoldsViaSome @Flat) q) :
    let Z := twoFibreProductStack r q
    let z : StackInGroupoids.Hom Z D := fst r q
    let V := twoFibreProductStack d z
    let t : StackInGroupoids.Hom V T := fst d z
    let l : StackInGroupoids.Hom V Z := snd d z
    ∃ (hZ : IsAlgebraicStack Z) (hV : IsDeligneMumford V),
      IsRepresentableWith (fun _ _ _ => True) l ∧
      ∀ (P : RelativeDmCotangentPresentation d) (L : RelativeDmCotangentPresentation l),
        IsIso (RelativeDmCotangentDescent hT hV hD hZ d l t z (iso d z) P L).val := by
  intro Z z V t l
  have hZ := twoFibreProduct_isAlgebraicStack r q hD hB hC
  have hf := twoFiberProductFst_isRepresentableWith_gen r q D.isGroupoid C.isGroupoid hq
  have hr : IsRepresentableWith (fun _ _ _ => True) z :=
    ⟨hf.1, hf.2.1, fun W m => (hf.2.2 W m).elim fun A _ => ⟨A, trivial⟩⟩
  have hV := twoFibreProductStack_isDeligneMumford d z hT hD hZ hr
  refine ⟨hZ,hV,twoFibreProductSnd_isRepresentableWith d z hd, ?_⟩
  intro P L
  refine stackCotangentFlatBaseChange_comparison_iso hT hV hD hZ d l z hr t (iso d z)
    (Or.inr hf) ?_ P L (smallEtaleHasDerivedCategory T) (smallEtaleHasDerivedCategory V)
  intro W
  exact (show (𝟭 (V.toSchPseudofunctor.obj ⟨op W⟩)).IsEquivalence by infer_instance)

end HodgeAtoms.Stack
