module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_truncated_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open CategoryTheory.Limits
open HodgeAtoms.Stack
open CategoryTheory.Pretriangulated

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Derived pullback keeps the low-degree exactness of a morphism whose ends lie in
degrees at most zero: if `φ : K ⟶ L` is invertible on `H⁰` and surjective on `H⁻¹`,
then so is its derived pullback along any morphism of Deligne–Mumford stacks. -/
theorem dmStackDerivedPullback_homology_iso_epi
    {X F : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    {K L : DerivedCategory (DifferentialStackModules X)} (φ : K ⟶ L)
    (hK : K.IsLE 0) (hL : L.IsLE 0)
    (h0 : IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map φ))
    (hm1 : Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules X) (-1)).map φ)) :
    IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules F) 0).map
        ((dmStackDerivedPullback i hX hF).map φ)) ∧
      Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules F) (-1)).map
        ((dmStackDerivedPullback i hX hF).map φ)) := by
  let pull := dmStackDerivedPullback i hX hF
  have hstr := CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures
    (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing F.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism i hX hF)
  obtain ⟨_, hTri⟩ := hstr.1
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle φ
  let T : Triangle (DerivedCategory (DifferentialStackModules X)) := Triangle.mk φ g h
  have hT : T ∈ distTriang _ := hT
  have hZ : Z.IsLE (-2) := by
    rw [DerivedCategory.isLE_iff]
    intro n hn
    have hA : ∀ m : ℤ, 0 < m →
        IsZero ((DerivedCategory.homologyFunctor (DifferentialStackModules X) m).obj T.obj₁) :=
      fun m hm => (DerivedCategory.isLE_iff T.obj₁ 0).1 hK m hm
    have hB : ∀ m : ℤ, 0 < m →
        IsZero ((DerivedCategory.homologyFunctor (DifferentialStackModules X) m).obj T.obj₂) :=
      fun m hm => (DerivedCategory.isLE_iff T.obj₂ 0).1 hL m hm
    have hn' : n = -1 ∨ n = 0 ∨ 1 ≤ n := by omega
    rcases hn' with rfl | rfl | h
    · have hex := DerivedCategory.HomologySequence.exact₂ T hT (-1)
      have hg :
          (DerivedCategory.homologyFunctor (DifferentialStackModules X) (-1)).map T.mor₂ = 0 :=
        hex.epi_f_iff.mp hm1
      let d := DerivedCategory.HomologySequence.δ T (-1) 0 (by omega)
      haveI hmono : Mono d :=
        (DerivedCategory.HomologySequence.exact₃ T hT (-1) 0 (by omega)).mono_g hg
      have hd0 : d = 0 := by
        haveI : IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map
            T.mor₁) := h0
        exact (cancel_mono ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map
          T.mor₁)).mp (by
          rw [zero_comp, DerivedCategory.HomologySequence.δ_comp T hT (-1) 0 (by omega)])
      exact (IsZero.iff_id_eq_zero _).mpr ((cancel_mono d).mp (by
        rw [Category.id_comp, zero_comp, hd0]))
    · haveI : IsIso ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map
          T.mor₁) := h0
      have hex := DerivedCategory.HomologySequence.exact₂ T hT 0
      have hg : (DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map T.mor₂ = 0 :=
        hex.epi_f_iff.mp (IsIso.epi_of_iso _)
      let d := DerivedCategory.HomologySequence.δ T 0 1 (by omega)
      haveI hmono : Mono d :=
        (DerivedCategory.HomologySequence.exact₃ T hT 0 1 (by omega)).mono_g hg
      exact IsZero.of_mono d (hA 1 (by omega))
    · exact (DerivedCategory.HomologySequence.exact₃ T hT n (n + 1) (by omega)).isZero_of_both_isZero
        (hB n (by omega)) (hA (n + 1) (by omega))
  have hPZ : (pull.obj Z).IsLE (-2) := hstr.2.1 (-2) Z hZ
  have hT' := hTri.map_distinguished T hT
  have hPZ0 : IsZero ((DerivedCategory.homologyFunctor (DifferentialStackModules F) 0).obj
      (pull.obj T.obj₃)) :=
    (DerivedCategory.isLE_iff _ (-2)).1 hPZ 0 (by omega)
  have hPZm1 : IsZero ((DerivedCategory.homologyFunctor (DifferentialStackModules F) (-1)).obj
      (pull.obj T.obj₃)) :=
    (DerivedCategory.isLE_iff _ (-2)).1 hPZ (-1) (by omega)
  constructor
  · haveI hmono : Mono ((DerivedCategory.homologyFunctor (DifferentialStackModules F) 0).map
        (pull.map φ)) := by
      exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff
        _ hT' (-1) 0 (by omega)).2 (hPZm1.eq_zero_of_src _)
    haveI hepi : Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules F) 0).map
        (pull.map φ)) := by
      exact (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff
        _ hT' 0).2 (hPZ0.eq_zero_of_tgt _)
    exact isIso_of_mono_of_epi _
  · exact (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff
      _ hT' (-1)).2 (hPZm1.eq_zero_of_tgt _)

end HodgeAtoms
