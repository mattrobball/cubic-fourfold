module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.cotangent_target_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open scoped Pseudofunctor.StrongTrans

universe u

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

set_option backward.isDefEq.respectTransparency false in
/-- Pasting a square with a comparison inducing an isomorphism on relative
cotangent complexes changes the descended map only by a source isomorphism. -/
theorem relativeDmCotangentDescent_postcomp
    {Y Y' X S : StackInGroupoids.{u}} {B : Scheme.{u}}
    (hY : IsDeligneMumford Y) (hY' : IsDeligneMumford Y')
    (hB : IsAlgebraicStack (schemeStack B))
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (p : St Y ⟶ St (schemeStack B)) (p' : St Y' ⟶ St (schemeStack B))
    (E : St Y ⟶ St Y') (w : E ≫ p' ≅ p ≫ 𝟙 (St (schemeStack B)))
    (f : St X ⟶ St S) (F : St X ⟶ St Y)
    (h h' : St S ⟶ St (schemeStack B)) (hh : h' = h)
    (e : F ≫ p ≅ f ≫ h) (e' : (F ≫ E) ≫ p' ≅ f ≫ h')
    (A : RelativeDmCotangentPresentation p) (A' : RelativeDmCotangentPresentation p')
    (D : RelativeDmCotangentPresentation f)
    [HasDerivedCategory.{u+1} (DifferentialStackModules Y)]
    [HasDerivedCategory.{u+1} (DifferentialStackModules Y')]
    [HasDerivedCategory.{u+1} (DifferentialStackModules X)]
    (hE : IsIso (RelativeDmCotangentDescent hY' hY hB hB p' p E (𝟙 _) w A' A).val) :
    ∃ i : (dmStackDerivedPullback (F ≫ E) hY' hX).obj (A'.cotangentObject hY' hB) ≅
        (dmStackDerivedPullback F hY hX).obj (A.cotangentObject hY hB),
      i.hom ≫ (RelativeDmCotangentDescent hY hX hB hS p f F h e A D).val =
        (RelativeDmCotangentDescent hY' hX hB hS p' f (F ≫ E) h' e' A' D).val := by
  have hh' : h' = h ≫ 𝟙 (St (schemeStack B)) :=
    hh.trans (hom_schemeStack_eq_of_iso (X := S) (S := B) (rightUnitor h).symm)
  clear hh
  subst h'
  let t := associator F E p' ≪≫ whiskerLeftIso F w ≪≫ (associator F p (𝟙 _)).symm ≪≫
    whiskerRightIso e (𝟙 _) ≪≫ associator f h (𝟙 _)
  have ht := iso_to_schemeStack_eq (S := X) (T := B) e' t
  subst e'
  let c := (RelativeDmCotangentDescent hY' hY hB hB p' p E (𝟙 _) w A' A).val
  let J := dmStackDerivedPullback F hY hX
  let γ := (dmDerivedPullbackCompIso E F hY' hY hX).app (A'.cotangentObject hY' hB)
  refine ⟨γ ≪≫ J.mapIso (asIso c), ?_⟩
  rw [Iso.trans_hom, Category.assoc]
  exact (relativeDmCotangentDescent_comp hY' hY hX hB hB hS
    (e := w) (e' := e) A' A D).symm

end HodgeAtoms.Stack
