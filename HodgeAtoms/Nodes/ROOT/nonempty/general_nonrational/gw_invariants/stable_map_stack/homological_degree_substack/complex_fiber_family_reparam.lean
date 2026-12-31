module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data_public.complexFiberFamilyOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)

local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)

/-- Two explicit projective-line parametrizations of the fiber components give, on each
component, maps to `Y` that differ by an automorphism of `P^1` over `Spec ℂ`. -/
@[blueprint "complex_fiber_family_reparam"]
theorem complexFiberFamilyOf_reparam (Y : Over B) {S : Over B} (n : ℕ)
    (ξ : Stack.MarkedMapObject Y.hom S.hom n) (s : ComplexPoint S)
    (p₁ p₂ : ComplexFiberParametrization Y n ξ s) (v : complexFiberComponents Y n ξ s) :
    ∃ a : P ≅ P, complexFiberFamilyOf Y n ξ s p₁ v = a.hom ≫ complexFiberFamilyOf Y n ξ s p₂ v := by
  let π := ξ.of.obj.curve.toBase
  let s₀ : B ⟶ S.left := s.left
  let D : Scheme := pullback π s₀
  let ρ : D ⟶ B := pullback.snd π s₀
  have : PrestableFamily π := ξ.of.obj.curve.prestableFamily
  have : PrestableFamily ρ := inferInstanceAs (PrestableFamily (pullback.snd π s₀))
  have : IsProper ρ := inferInstance
  have hn := prestableFamily_geometricFiber_nodal π ℂ s₀
  have : IsReduced D := hn.1
  -- Both parametrizations use the same normalized component over `v`.
  have hZ : p₁.component v = p₂.component v := by
    obtain ⟨_, _, _, -, hbij, -⟩ := generic_point_normalization_geometry ℂ D ρ hn.2.1
    exact hbij.injOn (p₁.component_mem v) (p₂.component_mem v)
      ((p₁.closure_image v).trans (p₂.closure_image v).symm)
  let N := (pullback ξ.of.obj.curve.toBase s.left).fromGenericPointScheme.normalization
  let j := N.isoOfEq (congrArg (fun Z => N.irreducibleComponentOpen Z) hZ)
  have hj : j.hom ≫ (N.irreducibleComponentOpen (p₂.component v)).ι =
      (N.irreducibleComponentOpen (p₁.component v)).ι :=
    Scheme.isoOfEq_hom_ι _ _
  let a₀ : ℙ(Fin 2; B) ≅ ℙ(Fin 2; B) := p₁.iso v ≪≫ j ≪≫ (p₂.iso v).symm
  have ha₀ : a₀.hom ≫ (p₂.iso v).hom = (p₁.iso v).hom ≫ j.hom := by
    simp [a₀]
  have hw : a₀.hom ≫ ProjectiveSpace.toBase (Fin 2) B = ProjectiveSpace.toBase (Fin 2) B := by
    conv_lhs => rw [← p₂.iso_over v]
    rw [reassoc_of% ha₀, reassoc_of% hj]
    exact p₁.iso_over v
  refine ⟨Over.isoMk a₀ hw, ?_⟩
  apply Over.OverMorphism.ext
  rw [Over.comp_left, complexFiberFamilyOf_left, complexFiberFamilyOf_left]
  show _ = a₀.hom ≫ _
  rw [reassoc_of% ha₀, reassoc_of% hj]

end HodgeAtoms
