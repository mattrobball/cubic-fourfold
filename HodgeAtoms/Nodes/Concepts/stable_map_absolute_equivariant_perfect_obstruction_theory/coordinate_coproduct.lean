module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.monomial_coproduct
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.character_reindex
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reynolds_data

public noncomputable section

open Opposite CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option warn.classDefReducibility false in
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

open MonoidalCategory

set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false


/-- The action of a coordinate character on a module. -/
def coordinateMonomialEndo {S : Scheme.{0}} {r : ℕ} (X : StackOver S)
    (i : TauCeti.SplitTorus.characterGroup (Fin r))
    (N : DifferentialStackModules (groupSchemeActionProduct
      (splitTorusOver S (ULift.{0} (Fin r))).X X).X) : N ⟶ N :=
  (λ_ N).inv ≫ (splitTorusMonomialMultiplication X i ▷ N) ≫ (λ_ N).hom

/-- The coordinate action is scalar multiplication via the left unitor. -/
theorem coordinateMonomialEndo_eq {S : Scheme.{0}} {r : ℕ} (X : StackOver S)
    (i : TauCeti.SplitTorus.characterGroup (Fin r))
    (N : DifferentialStackModules (groupSchemeActionProduct
      (splitTorusOver S (ULift.{0} (Fin r))).X X).X) :
    coordinateMonomialEndo X i N =
      (λ_ N).inv ≫ (splitTorusMonomialMultiplication X i ▷ N) ≫ (λ_ N).hom := by rfl

/-- The standard coproduct together with its normalized character. -/
theorem coinductionCoordinateCoproduct {S : Scheme.{0}} (r : ℕ) (X : StackOver S)
    (hX : IsDeligneMumford X.X) :
    let T := splitTorusOver S (ULift.{0} (Fin r))
    let p := groupSchemeActionProjectionPseudofunctor T.X X
    let hp := groupSchemeActionProduct_isDeligneMumford T X hX
    IsNormalizedCharacterCofan (I := TauCeti.SplitTorus.characterGroup (Fin r))
      (C := DifferentialStackModules X.X)
      (D := DifferentialStackModules (groupSchemeActionProduct T.X X).X)
      (P := dmModulePullback p hX hp)
      (R := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hp))
      (dmModulePullbackAdj p hX hp)
      (coordinateMonomialEndo (r := r) X)
      (fun N => SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) N) := by
  dsimp only
  let T := splitTorusOver S (ULift.{0} (Fin r))
  let p := groupSchemeActionProjectionPseudofunctor T.X X
  let hp := groupSchemeActionProduct_isDeligneMumford T X hX
  apply IsNormalizedCharacterCofan.of_colimit
  intro F hF
  refine ⟨?_, ?_⟩
  rotate_left
  · simp only [coordinateMonomialEndo_eq]
    have hx := splitTorus_monomialCofan r X hX F hF
    dsimp only at hx
    exact hx
  let P := dmModulePullback p hX hp
  change (λ_ (P.obj F)).inv ≫ (splitTorusMonomialMultiplication X (0 : Fin r → ℤ) ▷ P.obj F) ≫
    (λ_ (P.obj F)).hom = 𝟙 (P.obj F)
  rw [splitTorusMonomialMultiplication_zero]
  change (λ_ (P.obj F)).inv ≫ (𝟙 (𝟙_ (DifferentialStackModules (groupSchemeActionProduct T.X X).X)) ▷ P.obj F) ≫ (λ_ (P.obj F)).hom = 𝟙 (P.obj F)
  simp only [id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

end HodgeAtoms
