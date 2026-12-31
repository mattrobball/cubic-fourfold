module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.flatPrefixesBaseChange

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback)

open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

/-- A weakly regular sequence on an affine chart whose initial segments have flat quotients stays
weakly regular on the base change of the chart. -/
theorem isWeaklyRegular_of_isPullback_flatPrefixes {R R' : Type u} [CommRing R] [CommRing R']
    {P P' : Scheme.{u}} {p : P ⟶ Spec (CommRingCat.of R)} {p' : P' ⟶ Spec (CommRingCat.of R')}
    (φ : R →+* R') {h : P' ⟶ P} (sqp : IsPullback h p' p (Spec.map (CommRingCat.ofHom φ)))
    {A A' : CommRingCat.{u}} (a : Spec A ⟶ P) (a' : Spec A' ⟶ P') (χ : A ⟶ A')
    (sqa : IsPullback a' (Spec.map χ) h a) (ρ : R →+* A)
    (hρ : a ≫ p = Spec.map (CommRingCat.ofHom ρ)) {c : ℕ} (r : Fin c → A)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (hflat : ∀ j ≤ c, ((Ideal.Quotient.mk (Ideal.ofList ((List.ofFn r).take j))).comp ρ).Flat) :
    RingTheory.Sequence.IsWeaklyRegular A' (List.ofFn (χ.hom ∘ r)) := by
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : R' →+* A', a' ≫ p' = Spec.map (CommRingCat.ofHom ρ') :=
    ⟨(Spec.preimage (a' ≫ p')).hom, by simp⟩
  have s := sqa.flip.paste_vert sqp
  rw [hρ, hρ'] at s
  have s1 : IsPullback (Scheme.Spec.map χ.op) (Scheme.Spec.map (CommRingCat.ofHom ρ').op)
      (Scheme.Spec.map (CommRingCat.ofHom ρ).op) (Scheme.Spec.map (CommRingCat.ofHom φ).op) := s
  have s2 := (IsPullback.of_map Scheme.Spec (Scheme.Spec.map_injective (by
    rw [Functor.map_comp, Functor.map_comp]; exact s1.w)) s1).unop
  exact isWeaklyRegular_pushout_of_flatPrefixes ρ φ ρ' χ.hom s2.flip r hreg hflat

end HodgeAtoms
