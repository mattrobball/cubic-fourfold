module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmEtaleDerivedTwoMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.stage_arrow

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Invertibility of cotangent base change can be checked after an equivalence of
the base with a scheme. -/
theorem isIso_relativeDmCotangentDescent_of_scheme_base
    {X B P U : StackInGroupoids.{0}} {Q : Scheme.{0}}
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P)
    (hB : IsAlgebraicStack B) (hU : IsAlgebraicStack U)
    (hQ : IsAlgebraicStack (schemeStack Q))
    {f : St X ⟶ St B} {z : St X ⟶ St (schemeStack Q)} {u : St P ⟶ St U}
    (p : St P ⟶ St X) (b : St U ⟶ St B) (π : St U ⟶ St (schemeStack Q))
    (s : StackInGroupoids.Hom B (schemeStack Q)) (hs : s.IsFiberwiseEquiv)
    (c : p ≫ f ≅ u ≫ b) (d : p ≫ z ≅ u ≫ π)
    (e : f ≫ s ≅ z) (β : b ≫ s ≅ π)
    (A : RelativeDmCotangentPresentation f) (Z : RelativeDmCotangentPresentation z)
    (C : RelativeDmCotangentPresentation u)
    (hi : IsIso (RelativeDmCotangentDescent hX hP hQ hU z u p π d Z C).val) :
    IsIso (RelativeDmCotangentDescent hX hP hB hU f u p b c A C).val := by
  let i := 𝟙 (St X)
  let ci : i ≫ z ≅ f ≫ s := Bicategory.leftUnitor z ≪≫ e.symm
  have he := isIso_relativeDmCotangentDescent_of_equiv hX hX hQ hB z f i
    (StackInGroupoids.Hom.isFiberwiseEquiv_id X) s hs ci Z A
  have H := relativeDmCotangentDescent_comp hX hX hP hQ hB hU (e := ci) (e' := c) Z A C
  have h := relativeDmCotangentDescent_val_congr_bottom Z C hX hP hQ hU
    (g := p ≫ i) (h := b ≫ s) (h' := π) (β := β)
    (e := Bicategory.associator p i z ≪≫ Bicategory.whiskerLeftIso p ci ≪≫
      (Bicategory.associator p f s).symm ≪≫ Bicategory.whiskerRightIso c s ≪≫
      Bicategory.associator u b s) rfl
  have h' := relativeDmCotangentDescent_val_congr_left _ _ Z C hX hP hQ hU
    (α := Bicategory.rightUnitor p) (e' := d) (e := (Bicategory.associator p i z ≪≫ Bicategory.whiskerLeftIso p ci ≪≫ (Bicategory.associator p f s).symm ≪≫ Bicategory.whiskerRightIso c s ≪≫ Bicategory.associator u b s) ≪≫ Bicategory.whiskerLeftIso u β) (stackHomToScheme_ext _ _)
  have heq := H.symm.trans (h.trans h'.symm)
  rw [← Category.assoc] at heq
  exact IsIso.of_isIso_fac_left heq
end HodgeAtoms
