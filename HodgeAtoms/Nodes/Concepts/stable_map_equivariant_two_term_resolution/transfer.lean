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

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.projection
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.transport
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.compact
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
public noncomputable section

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

open MonoidalCategory

/-- Pull back a standard character expansion along a change of product coordinates.
Independence needs no finiteness assumption on the source. -/
theorem dmOrbitProjectionTransfer {X : StackOver (Spec (CommRingCat.of ℂ))}
    (hX : IsDeligneMumford X.X) {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (q : StackInGroupoids.Hom Y X.X) (r : ℕ) :
    let T := splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))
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
        ∀ (B F : DifferentialStackModules X.X),
          SheafOfModules.isQuasicoherent
            (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) F →
          (∀ (s : Finset I) (w : I → (B ⟶ F)),
            (∑ i ∈ s, A.map (w i) ≫ (c i).hom.app (A.obj F)) = 0 → ∀ i ∈ s, w i = 0) ∧
          (dmFiniteTypeProperStacks.IsFiniteTypeStack X ∧ B.IsFiniteType →
            ∀ x : A.obj B ⟶ A.obj F, ∃ (s : Finset I) (w : I → (B ⟶ F)),
              x = ∑ i ∈ s, A.map (w i) ≫ (c i).hom.app (A.obj F)) := by
  classical
  intro T p hp I A k hk hK c hc B F hF
  let P := dmModulePullback p hX hp
  let K := dmModulePullback k hp hY
  have : K.Additive := dmModulePullback_additive k hp hY
  let e : P ⋙ K ≅ A := dmModulePullbackComp k p hY hp hX ≪≫ dmModulePullbackCongr hX hY hk
  let t := fun i : TauCeti.SplitTorus.characterGroup (Fin r) =>
    (λ_ (P.obj F)).inv ≫ (splitTorusMonomialMultiplication X i ▷ P.obj F) ≫ (λ_ (P.obj F)).hom
  have h := dmOrbitStandardProjection r X hX B F hF
  refine dmOrbitTransport P K A e (B:=B) (F:=F) t c (fun i => hc i (P.obj F))
    (dmFiniteTypeProperStacks.IsFiniteTypeStack X ∧ B.IsFiniteType) ⟨h.1,?_⟩
  rintro ⟨hft,hB⟩
  exact h.2 (finiteSupport_of_finiteType_dm hX hft (fun _ : ULift.{1} I => F))

end HodgeAtoms
