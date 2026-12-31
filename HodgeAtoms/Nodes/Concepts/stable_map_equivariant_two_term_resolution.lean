module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.compat_square_quasi_iso
import HodgeAtoms.Nodes.Concepts.presentation_square_cochain_compat_double
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.point_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.generator
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.truncate
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.left
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pullback

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- A cochain-linearized perfect complex of amplitude [-1,0] on the actual
stable-map stack admits a two-bundle linearized resolution. The derived marking
intertwines the original cochain action on the full action product. -/
@[blueprint "stable_map_equivariant_two_term_resolution"]
theorem stableMapEquivariantTwoTermResolution (Y : SmoothProjectiveComplexVariety)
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
    let derivedG := smallEtaleHasDerivedCategory G.X
    ∀ (K : DerivedCategory (DifferentialStackModules M.X))
      (hTriple : IsDeligneMumford (tripDom (G := T.X) M.toBase))
      (desc : EquivariantActionGroupoidDescent S T.X hM a K hG derivedG hTriple
        (smallEtaleHasDerivedCategory _))
      (C : CochainComplex (DifferentialStackModules M.X) ℤ)
      (linearization : ∀ i : ℤ, DmStackModuleLinearization S T.X hM a hG hTriple (C.X i))
      (naturality : ∀ i : ℤ,
        (dmModulePullback projection hM hG).map (C.d i (i + 1)) ≫
            (linearization (i + 1)).lin.hom =
          (linearization i).lin.hom ≫ (dmModulePullback a.smul hM hG).map (C.d i (i + 1)))
      (marking : DerivedCategory.Q.obj C ≅ K),
      (∀ i, (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))) (C.X i)) →
      (∃ j : ℤ, C.IsStrictlyLE j) →
      PerfectAmplitudeComplex M.X hM K →
      CochainPresentationCompatSquare hM a hG hTriple desc C linearization naturality marking →
      ∃ (P : GlobalTwoTermPresentation M.X hM K)
        (lin : EquivariantTwoTermLinearization S T.X hM a K P hG),
        EquivariantTwoTermLinearization.PresentationSquare S T.X hM lin derivedG desc := by
  intro S M hM G hG a projection derivedG K ht desc C l hl m hq _ hK hs
  have hf : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) a.smul :=
    isRepresentableWith_fst_of_isTwoCartesian (isTwoCartesian_groupSchemeAction a)
      (schemeStackMap_representableFlat T.X.hom)
  obtain ⟨D, r, hr, e, he, hD, hqD, ee⟩ :=
    exists_equivariantLowerTruncation hM a hG ht C l hl m hK hq
  let := (DerivedCategory.isIso_Q_map_iff_quasiIso (DifferentialStackModules M.X) e).mpr he
  let mD := (asIso (DerivedCategory.Q.map e)).symm ≪≫ m
  have sD := cochainPresentationCompatSquare_of_quasiIso_forward hM a hG ht desc
    l hl r hr e ee m mD (by simp [mD]) hs
  obtain ⟨B, hB, b, u, hu, eu⟩ :=
    stableMapEquivariantCycleGenerator Y T hT n β act K ht D r hr mD hqD hK
  obtain ⟨N, d, v, hd, f, hfi, ef⟩ :=
    equivariantPullbackDouble hM a hG ht D r hr mD hK hD B b u hu eu
  let := (DerivedCategory.isIso_Q_map_iff_quasiIso (DifferentialStackModules M.X) f).mpr hfi
  let w := asIso (DerivedCategory.Q.map f) ≪≫ mD
  have hN := finiteLocallyFreeLeftOfPerfect hM hK d hB w
  let R : GlobalTwoTermPresentation M.X hM K := GlobalTwoTermPresentation.of hM d hN hB (E := K) w
  let L : EquivariantTwoTermLinearization S T.X hM a K R hG := ⟨ht, v, b, hd⟩
  refine ⟨R, L, (presentationSquare_iff_cochainPresentationCompatSquare_double hM L
    derivedG desc).mpr ?_⟩
  exact cochainPresentationCompatSquare_of_quasiIso_backward hM a hG ht desc
    (twoTermDoubleLinearization hM L) (twoTermDoubleLinearization_diff_eq hM L)
    r hr f (ef (twoTermDoubleLinearization hM L)
      (twoTermDoubleLinearization_neg_one hM L) (twoTermDoubleLinearization_sub_one hM L)) w mD rfl hf sD

end HodgeAtoms
