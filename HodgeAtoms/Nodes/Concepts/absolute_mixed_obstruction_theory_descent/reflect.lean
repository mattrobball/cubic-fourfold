module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_truncated_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero.smooth_surjective_pullback_zero_geometric_stalks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero.geometric_stalks_detect_zero_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.slice_top_cohomology_pullback

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open HodgeAtoms.Stack
open CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Detect the two obstruction-theory conditions after smooth surjective pullback.
First detect vanishing of the top cohomology of the cone, then repeat one degree down. -/
theorem smoothSurjective_reflects_lowDegree
    {X F : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hi : SmoothSurjectiveDMStackHom hF hX i)
    {K L : DerivedCategory (DifferentialStackModules X)} (φ : K ⟶ L)
    (hK : K.IsLE 0) (hL : L.IsLE 0)
    (h0 : IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules F) 0).map
      ((dmStackDerivedPullback i hX hF).map φ)))
    (hm1 : Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules F) (-1)).map
      ((dmStackDerivedPullback i hX hF).map φ))) :
    IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map φ) ∧
      Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules X) (-1)).map φ) := by
  let pull := dmStackDerivedPullback i hX hF
  have hstr := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures
    (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing F.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism i hX hF)
  obtain ⟨cs, hTri⟩ := hstr.1
  letI : pull.CommShift ℤ := cs
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle φ
  let T : Triangle (DerivedCategory (DifferentialStackModules X)) := Triangle.mk φ g h
  have hT : T ∈ distTriang _ := hT
  have hZ : Z.IsLE 0 := by
    rw [DerivedCategory.isLE_iff]
    intro n hn
    exact (DerivedCategory.HomologySequence.exact₃ T hT n (n + 1) (by omega)).isZero_of_both_isZero
      ((DerivedCategory.isLE_iff L 0).mp hL n hn)
      ((DerivedCategory.isLE_iff K 0).mp hK (n + 1) (by omega))
  let U := pull.mapTriangle.obj T
  have hU : U ∈ distTriang _ := hTri.map_distinguished T hT
  have hIso : IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules F) 0).map
      U.mor₁) := h0
  have hzero (n : ℤ) (hn : Z.IsLE n)
      (hz : IsZero ((DerivedCategory.homologyFunctor (DifferentialStackModules F) n).obj
        (pull.obj Z))) :
      IsZero ((DerivedCategory.homologyFunctor (DifferentialStackModules X) n).obj Z) := by
    have e := Sheaf.ringedToposTotalLeftPullback_homologyIso _ _
      (inducedEtaleRingedToposMorphism i hX hF) n Z
    exact geometricStalks_detectZeroModule _
      (smoothSurjectivePullbackZero_allModules hX hF i hi _ (IsZero.of_iso hz e.symm))
  have hz₀ := hzero 0 hZ (by
    have hg := (DerivedCategory.HomologySequence.exact₂ U hU 0).epi_f_iff.mp
      (IsIso.epi_of_iso _)
    let d := DerivedCategory.HomologySequence.δ U 0 1 (by omega)
    haveI : Mono d := (DerivedCategory.HomologySequence.exact₃ U hU 0 1 (by omega)).mono_g hg
    exact IsZero.of_mono d ((DerivedCategory.isLE_iff (pull.obj K) 0).mp
      (hstr.2.1 0 K hK) 1 (by omega)))
  have hZm : Z.IsLE (-1) := by
    rw [DerivedCategory.isLE_iff]
    intro n hn
    by_cases h : n = 0
    · subst n
      exact hz₀
    exact (DerivedCategory.isLE_iff Z 0).mp hZ n (by omega)
  have hzm := hzero (-1) hZm (by
    have hg := (DerivedCategory.HomologySequence.exact₂ U hU (-1)).epi_f_iff.mp hm1
    let d := DerivedCategory.HomologySequence.δ U (-1) 0 (by omega)
    haveI : Mono d := (DerivedCategory.HomologySequence.exact₃ U hU (-1) 0 (by omega)).mono_g hg
    have hd : d = 0 :=
      (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff U hU (-1) 0 (by omega)).mp
        (IsIso.mono_of_iso _)
    exact (IsZero.iff_id_eq_zero _).mpr ((cancel_mono d).mp (by
      rw [Category.id_comp, zero_comp, hd])))
  constructor
  · haveI hmono : Mono ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map
        φ) := by
      exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff
        T hT (-1) 0 (by omega)).2 (hzm.eq_zero_of_src _)
    haveI hepi : Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map
        φ) := by
      exact (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff
        T hT 0).2 (hz₀.eq_zero_of_tgt _)
    exact isIso_of_mono_of_epi _
  · exact (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff
      T hT (-1)).2 (hzm.eq_zero_of_tgt _)

end HodgeAtoms.Stack
