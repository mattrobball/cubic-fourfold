module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.presentation_square_cochain_compat_double

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.tests
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frames
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.cycle_map

public noncomputable section

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- For the postcomposition action of a split torus on the fixed degree stable map stack of a smooth projective complex variety, let C be a termwise linearized complex with equivariant differential representing a perfect object of amplitude [−1,0]. Assume quasi-coherence in nonnegative degrees. A finite locally free linearized module maps to the zero cycles, equivariantly after inclusion in degree zero, inducing an epimorphism onto H⁰. -/
theorem stableMapEquivariantCycleGenerator (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    letI := degreeStableMapProperty_isClosed Y n β
    let S := Spec (CommRingCat.of ℂ)
    let M := stableMapDMRealization Y n β
    let hM := (stableMapDMRealization_properties.{0} Y n β).2.2.2.1
    let G := groupSchemeActionProduct T.X M
    let hG := groupSchemeActionProduct_isDeligneMumford T M hM
    let a := act.descendedAction
    let projection := groupSchemeActionProjectionPseudofunctor T.X M
    ∀ (K : DerivedCategory (DifferentialStackModules M.X))
      (hTriple : IsDeligneMumford (tripDom (G := T.X) M.toBase))
      (C : CochainComplex (DifferentialStackModules M.X) ℤ)
      (linearization : ∀ i : ℤ, DmStackModuleLinearization S T.X hM a hG hTriple (C.X i))
      (naturality : ∀ i : ℤ,
        (dmModulePullback projection hM hG).map (C.d i (i + 1)) ≫
            (linearization (i + 1)).lin.hom =
          (linearization i).lin.hom ≫ (dmModulePullback a.smul hM hG).map (C.d i (i + 1)))
      (marking : DerivedCategory.Q.obj C ≅ K),
      (∀ i : ℤ, 0 ≤ i → (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))) (C.X i)) →
      PerfectAmplitudeComplex M.X hM K →
      ∃ (B : DifferentialStackModules M.X)
        (_ : SheafOfModules.isFiniteLocallyFree
          (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor)) B)
        (b : DmStackModuleLinearization S T.X hM a hG hTriple B)
        (u : B ⟶ C.cycles 0),
        Epi (u ≫ C.homologyπ 0) ∧
        (dmModulePullback projection hM hG).map (u ≫ C.iCycles 0) ≫
          (linearization 0).lin.hom =
          b.lin.hom ≫ (dmModulePullback a.smul hM hG).map (u ≫ C.iCycles 0) := by
  intro S M hM G hG a projection K ht C l hl m hq hK
  have hft := (stableMapDMRealization_properties.{0} Y n β).2.2.1
  have hsep := (stableMapDMRealization_properties.{0} Y n β).2.2.2.2.1
  refine (affineCycleGenerators (X := M) hM hft C m hK).elim fun k h => ?_
  refine h.elim fun U hU => ?_
  refine hU.elim fun s hs => ?_
  refine (finiteKernelSections Y T hT n β act ht C (hq 0 le_rfl)
    (hq 1 (by decide)) k U s).elim fun B h => ?_
  refine h.elim fun hB h => ?_
  refine h.elim fun b h => ?_
  refine h.elim fun u hu => ?_
  exact equivariantCycleMap (M := M) hM hft hsep T hT a hG ht C l hl hq k U s hs B hB b u hu

end HodgeAtoms
