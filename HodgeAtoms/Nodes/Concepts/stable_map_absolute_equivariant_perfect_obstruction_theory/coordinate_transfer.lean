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
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.character_reindex
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reynolds_data

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coordinate_coproduct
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

/-- Change the target category of the coordinate monomial formula. -/
theorem coordinateCharacterTransfer {S : Scheme.{0}} (r : ℕ) (X : StackOver S)
    (hX : IsDeligneMumford X.X)
    {E : Type*} [Category* E]
    {A : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) ⥤ E}
    {R : E ⥤ SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))} (ad : A ⊣ R) :
    let T := splitTorusOver S (ULift.{0} (Fin r))
    let p := groupSchemeActionProjectionPseudofunctor T.X X
    let hp := groupSchemeActionProduct_isDeligneMumford T X hX
    let P := dmModulePullback p hX hp
    ∀ (K : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (groupSchemeActionProduct T.X X).X.toSchPseudofunctor)) ⥤ E),
    K.FullyFaithful → (P ⋙ K ≅ A) →
    ∀ (c : TauCeti.SplitTorus.characterGroup (Fin r) → (𝟭 E ≅ 𝟭 E)),
      (∀ (i : TauCeti.SplitTorus.characterGroup (Fin r))
          (N : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (groupSchemeActionProduct T.X X).X.toSchPseudofunctor))),
          K.map (coordinateMonomialEndo X i N) =
          (c i).hom.app (K.obj N)) →
    ∀ (F : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))),
      SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) F →
      Nonempty (IsColimit (Cofan.mk (R.obj (A.obj F))
        fun i : ULift.{1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
          ad.homEquiv F (A.obj F) ((c i.down).hom.app (A.obj F)))) ∧
        (c 1).hom.app (A.obj F) = 𝟙 _ := by
  have hn := coinductionCoordinateCoproduct r X hX
  dsimp only at hn ⊢
  exact coinductionNormalizedTransfer _ ad _ _ hn

end HodgeAtoms
