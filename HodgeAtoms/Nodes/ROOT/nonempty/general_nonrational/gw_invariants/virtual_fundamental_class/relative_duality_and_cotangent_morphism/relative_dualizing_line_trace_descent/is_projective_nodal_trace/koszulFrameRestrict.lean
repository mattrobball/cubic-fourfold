module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart.frameRestrict.api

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

/-- The frame of the nodal dualizing line on a chart restricts to smaller affine opens. -/
theorem nodalKoszulFrame_restrict
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))] (r : Fin c → A)
    (hI : (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) ≤ (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))).comap φ)
    (a : Spec (CommRingCat.of A) ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of (A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶ C) [Flat k]
    [Flat (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))) φ hI)) ≫ k)]
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (sq' : IsPullback (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))) φ hI)) ≫ k)
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r))))))) i (Spec.map (CommRingCat.ofHom φ) ≫ a))
    (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
      (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A))
    (hD : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj (((PresheafOfModules.sheafification (𝟙 (Proj (homogeneousSubmodule R M)).ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (projToSpec R M).base).homEquiv
          (Spec (CommRingCat.of R)).sheaf (Proj (homogeneousSubmodule R M)).sheaf).symm
            ⟨(projToSpec R M).c⟩).hom)) : (Proj (homogeneousSubmodule R M)).Modules))).IsQuasicoherent) :
    nodalKoszulFrame c b f i hi hr hs rank (CommRingCat.of A') (φ ∘ r) (Spec.map (CommRingCat.ofHom φ) ≫ a)
        (Spec.map (CommRingCat.ofHom (Ideal.quotientMap (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r)))) φ hI)) ≫ k) sq' (pullbackFrameRestrict _ k eE) (targetFrameRestrict _ a t) hD =
      lineFrameRestrict _ k
        (nodalKoszulFrame c b f i hi hr hs rank (CommRingCat.of A) r a k sq eE t hD) := by
  exact nodalKoszulFrame_restrict_aux c b f i hi hr hs rank φ r hI a k sq sq' eE t hD

end HodgeAtoms
