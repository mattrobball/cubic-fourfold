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

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coordinate_coproduct
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coordinate_transfer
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

/-- Adjoint characters give the normalized coproduct in the new coordinates. -/
theorem coinductionCharacterCoproduct {S : Scheme.{0}} {X : StackOver S}
    (hX : IsDeligneMumford X.X) {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (q : StackInGroupoids.Hom Y X.X) (r : ℕ) :
    let T := splitTorusOver S (ULift.{0} (Fin r))
    let p := groupSchemeActionProjectionPseudofunctor T.X X
    let hp := groupSchemeActionProduct_isDeligneMumford T X hX
    let I : Type := TauCeti.SplitTorus.characterGroup (Fin r)
    let A := dmModulePullback q hX hY
    ∀ (k : StackInGroupoids.Hom Y (groupSchemeActionProduct T.X X).X),
      Pseudofunctor.StrongTrans.vcomp k p = q →
      (dmModulePullback k hp hY).IsEquivalence →
      ∀ (c : I → (𝟭 (DifferentialStackModules Y) ≅ 𝟭 (DifferentialStackModules Y))),
        (∀ (i : TauCeti.SplitTorus.characterGroup (Fin r))
          (N : DifferentialStackModules (groupSchemeActionProduct T.X X).X),
          (dmModulePullback k hp hY).map
            ((λ_ N).inv ≫ (splitTorusMonomialMultiplication X i ▷ N) ≫ (λ_ N).hom) =
          (c i).hom.app ((dmModulePullback k hp hY).obj N)) →
        ∀ (F : DifferentialStackModules X.X),
          SheafOfModules.isQuasicoherent
            (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) F →
          Nonempty (IsColimit (Cofan.mk _ fun i : ULift.{1} I =>
            (dmModulePullbackAdj q hX hY).homEquiv F (A.obj F) ((c i.down).hom.app (A.obj F)))) ∧
          (c (1 : TauCeti.SplitTorus.characterGroup (Fin r))).hom.app (A.obj F) = 𝟙 _ := by
  intro T p hp I A k hk hK
  refine fun c hc => ?_
  have ht := coordinateCharacterTransfer r X hX (dmModulePullbackAdj q hX hY)
  dsimp only at ht
  refine ht
    (dmModulePullback k hp hY) (Functor.FullyFaithful.ofFullyFaithful _)
    (dmModulePullbackComp k p hY hp hX ≪≫ dmModulePullbackCongr hX hY hk) c ?_
  intro i N
  rw [coordinateMonomialEndo_eq]
  exact hc i N

end HodgeAtoms
