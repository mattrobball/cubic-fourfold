module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.AffineScheme
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_norm_coefficients_invariant
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_groupoid_target_appTop_injective
import TauCeti.RingTheory.Flat.Projective

/-!
# Integrality of the invariants map of a finite locally free groupoid

For an affine scheme groupoid (V, R, s, t, e, i, c), with source and target
finite locally free, the morphism from V to the spectrum of the equalizer of
s^♯ and t^♯ on global sections is integral (Stacks Project, Groupoids,
Lemma 39.23.4, Tag 03BJ). The groupoid includes its composition law; the
invariance of the norm polynomial follows from that law.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The canonical morphism from an affine scheme `V` to the spectrum of the
equalizer of the source and target maps of a finite locally free affine scheme
groupoid is integral (Stacks Project, Tag 03BJ / Groupoids, Lemma 39.23.4). -/
@[blueprint "finite_ff_groupoid_invariants_integral"]
theorem finite_ff_groupoid_invariants_integral
    {V R : Scheme.{u}} [IsAffine V] [IsAffine R]
    (G : AffineSchemeGroupoid V R)
    (hsFin : IsFinite G.source) (hsFlat : Flat G.source)
    (hsLfp : LocallyOfFinitePresentation G.source)
    (htFin : IsFinite G.target) (htFlat : Flat G.target)
    (htLfp : LocallyOfFinitePresentation G.target) :
    IsIntegralHom
      (V.isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom
          (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom)))) := by
  let A := Γ(V, ⊤)
  let B := Γ(R, ⊤)
  let s := G.source.appTop.hom
  let t := G.target.appTop.hom
  letI : Algebra A B := s.toAlgebra
  letI : IsFinite G.source := hsFin
  letI : Flat G.source := hsFlat
  letI : LocallyOfFinitePresentation G.source := hsLfp
  have hsFinite : s.Finite := Scheme.Hom.finite_appTop G.source
  have hsFlatRing : s.Flat := Scheme.Hom.flat_appTop G.source
  have hsFinitePresentation : s.FinitePresentation :=
    Scheme.Hom.finitePresentation_appTop G.source
  have hModuleFinite : Module.Finite A B := by
    rw [← RingHom.finite_algebraMap]
    simpa only [RingHom.algebraMap_toAlgebra] using hsFinite
  letI : Module.Finite A B := hModuleFinite
  have hModuleFlat : Module.Flat A B := by
    rw [← RingHom.flat_algebraMap_iff]
    simpa only [RingHom.algebraMap_toAlgebra] using hsFlatRing
  letI : Module.Flat A B := hModuleFlat
  have hAlgebraFinitePresentation : Algebra.FinitePresentation A B := by
    apply RingHom.finitePresentation_algebraMap.mp
    simpa only [RingHom.algebraMap_toAlgebra] using hsFinitePresentation
  have hModuleProjective : Module.Projective A B :=
    (TauCeti.moduleProjective_iff_flat_and_finitePresentation A B).2
      ⟨hModuleFlat, hAlgebraFinitePresentation⟩
  letI : Module.Projective A B := hModuleProjective
  have hcoeff (f : A) (i : ℕ) :
      (LinearMap.projectiveCharpolyRev (Algebra.lmul A B (t f))).coeff i ∈
        s.eqLocus t :=
    finite_groupoid_norm_coefficients_invariant G f i
  have hRing : Algebra.IsIntegral (s.eqLocus t) A :=
    ⟨fun f ↦ RingHom.isIntegral_of_coeff_projectiveCharpolyRev_mem_eqLocus t
      (finite_groupoid_target_appTop_injective G) f (hcoeff f)⟩
  have hSpec : IsIntegralHom
      (Spec.map (CommRingCat.ofHom (Subring.subtype (s.eqLocus t)))) := by
    rw [IsIntegralHom.SpecMap_iff]
    change (algebraMap (s.eqLocus t) A).IsIntegral
    exact (algebraMap_isIntegral_iff).2 hRing
  letI : IsIntegralHom
      (Spec.map (CommRingCat.ofHom (Subring.subtype (s.eqLocus t)))) := hSpec
  rw [IsIntegralHom.comp_iff]
  infer_instance

end HodgeAtoms.Stack
