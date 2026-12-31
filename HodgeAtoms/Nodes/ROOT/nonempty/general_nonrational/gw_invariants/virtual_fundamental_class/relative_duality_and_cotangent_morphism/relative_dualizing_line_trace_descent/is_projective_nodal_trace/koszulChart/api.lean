module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedAdjunction derivedPullbackComp
  derivedStructureSheaf pullback pullbackComp pullbackCongr pullbackId pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

local notation "D[" X ", " j "]" => DerivedCategory.singleFunctor (Scheme.Modules X) j

/-- The projective trace condition says: the trace is the composite of the normalized trace of
projective space with a map `κ` that satisfies the Koszul condition on every regular chart. -/
theorem isProjectiveNodalTrace_iff_koszulChart
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (τ : R[f].obj ((D[C, -1]).obj
      (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f))) ⟶ derivedStructureSheaf _) :
    let P := Proj (homogeneousSubmodule R M)
    let p := projToSpec R M
    let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj (Spec (CommRingCat.of R)).sheaf ⟶
        P.sheaf := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
      (Spec (CommRingCat.of R)).sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules := (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
    IsProjectiveNodalTrace c b f i hi τ ↔
      ∃ (τP : R[p].obj ((D[P, -((c + 1 : ℕ) : ℤ)]).obj (Proj.twistingSheaf
          (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ)))) ⟶ derivedStructureSheaf _)
        (_ : IsProjectiveSpaceNormalizedTrace (c + 1) b τP)
        (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
        (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
          Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
            i.conormal.obj.over U))
        (_ : Ω.IsQuasicoherent)
        (_ : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj
          ((pullback i).obj Ω)).IsQuasicoherent)
        (κ : R[i].obj ((D[C, -1]).obj (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f))) ⟶
          (D[Proj (homogeneousSubmodule R M), -((c + 1 : ℕ) : ℤ)]).obj
            (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ)))),
        τ = (Scheme.Modules.derivedPushforwardCompIso f i p hi).hom.app _ ≫ R[p].map κ ≫ τP ∧
        (∀ x : C, ∃
      (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ Proj (homogeneousSubmodule R M))
      (_ : IsOpenImmersion a)
      (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
      (_ : Flat k) (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
      (eI : (pullback a).obj i.ker.sheaf
        ≅ tilde (ModuleCat.of A (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
      (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
      (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
        (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A)),
      RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r) ∧
      IsOrderedConormalDeterminant i r a k sq eI eE ∧ ∃ y, k y = x) ∧
        ∀
        (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ Proj (homogeneousSubmodule R M))
        [IsOpenImmersion a]
        (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
        [Flat k] (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
        (eI : (pullback a).obj i.ker.sheaf
          ≅ tilde (ModuleCat.of A (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
        (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
        (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
          (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A)),
          RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r) →
          IsOrderedConormalDeterminant i r a k sq eI eE →
          IsNodalKoszulChart c b f i hi hr hs rank κ A r a k sq eE t := by
  intro P p α Ω
  constructor
  · rintro ⟨τP, hP, hr, hs, rank, hΩ, hD, κ, hκ, cover, tests⟩
    refine ⟨τP, hP, hr, hs, rank, hΩ, hD, κ, hκ, ?_, ?_⟩
    · intro x
      obtain ⟨A, r, a, ha, k, sq, eI, eE, t, hreg, hord, hx⟩ := cover x
      exact ⟨A, r, a, ha, k, MorphismProperty.of_isPullback sq.flip inferInstance,
        sq, eI, eE, t, hreg, hord, hx⟩
    · intro A r a _ k _ sq eI eE t hreg hord
      exact ⟨hΩ, hD, tests A r a k sq eI eE t hreg hord⟩
  · rintro ⟨τP, hP, hr, hs, rank, hΩ, hD, κ, hκ, cover, tests⟩
    refine ⟨τP, hP, hr, hs, rank, hΩ, hD, κ, hκ, ?_, ?_⟩
    · intro x
      obtain ⟨A, r, a, ha, k, -, sq, eI, eE, t, hreg, hord, hx⟩ := cover x
      exact ⟨A, r, a, ha, k, sq, eI, eE, t, hreg, hord, hx⟩
    · intro A r a _ k _ sq eI eE t hreg hord
      exact (tests A r a k sq eI eE t hreg hord).2.2

end HodgeAtoms
