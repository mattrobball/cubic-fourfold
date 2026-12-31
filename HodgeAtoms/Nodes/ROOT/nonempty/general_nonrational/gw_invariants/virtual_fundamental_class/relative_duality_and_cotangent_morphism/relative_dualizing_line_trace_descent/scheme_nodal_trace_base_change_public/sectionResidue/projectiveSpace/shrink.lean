module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso derivedPullbackStructureSheafIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor
local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

/-- Given a section of projective space with ordered basis and a point mapping into a specified affine open, there is an affine open neighborhood of the base point whose image under the section lies in both the specified open and one coordinate open. -/
theorem projectiveResidue_shrink {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (σ : Spec (CommRingCat.of R) ⟶ Proj (homogeneousSubmodule R M))
    (hσ : σ ≫ projToSpec R M = 𝟙 _)
    (A₀ : CommRingCat.{u}) (a₀ : Spec A₀ ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a₀]
    (x : Spec (CommRingCat.of R)) (hx : σ x ∈ Set.range a₀) :
    ∃ (R' : Type u) (_ : CommRing R') (φ : R →+* R') (_ : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)))
      (y : Spec (CommRingCat.of R'))
      (M' : Type u) (_ : AddCommGroup M') (_ : Module R' M')
      (_ : Module.Basis (ULift.{u} (Fin (n + 1))) R' M') (j : ULift.{u} (Fin (n + 1))),
      Spec.map (CommRingCat.ofHom φ) y = x ∧
      ∀ z, σ (Spec.map (CommRingCat.ofHom φ) z) ∈ Set.range a₀ ∧
        σ (Spec.map (CommRingCat.ofHom φ) z) ∈
          Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b j)) := by
  let V (j : ULift.{u} (Fin (n + 1))) :=
    Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b j))
  have hc : iSup V = ⊤ := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M _ b.span_eq
  have hm : σ x ∈ iSup V := by rw [hc]; trivial
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hm
  let U := σ ⁻¹ᵁ (a₀.opensRange ⊓ V j)
  have hu : x ∈ U := ⟨hx, hj⟩
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hw⟩ :=
    (Spec (CommRingCat.of R)).isBasis_affineOpens.exists_subset_of_mem_open hu U.is_open'
  change IsAffineOpen W at hW
  obtain ⟨y, hy⟩ := (show x ∈ Set.range hW.fromSpec by rw [hW.range_fromSpec]; exact hxW)
  let B := (Spec (CommRingCat.of R)).presheaf.obj (op W)
  let φ : R →+* B := (Spec.preimage hW.fromSpec).hom
  have he : Spec.map (CommRingCat.ofHom φ) = hW.fromSpec := Spec.map_preimage _
  have hi : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) := by rw [he]; infer_instance
  refine ⟨B, inferInstance, φ, hi, y, ULift.{u} (Fin (n + 1)) → B, inferInstance,
    inferInstance, Pi.basisFun B _, j, ?_, ?_⟩
  · rw [he]
    exact hy
  · intro z
    rw [he]
    apply hw
    rw [← hW.range_fromSpec]
    exact ⟨z, rfl⟩

end HodgeAtoms
