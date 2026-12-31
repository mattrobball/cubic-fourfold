module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulMapOver
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulMapOver.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulMapOverLemmas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.differentialsQuasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derivedHomGlueClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.chartExists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.chartMap.api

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

/-- For a projectively embedded nodal family whose embedding is regular of codimension `c`, there is
a map from the direct image of the shifted nodal line to the shifted twisting sheaf that satisfies
the Koszul condition on every chart with a regular sequence and its ordered frame. -/
theorem exists_nodalKoszulMap_of_regular
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U)) :
    ∃
    (κ : R[i].obj ((D[C, -1]).obj (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f))) ⟶
      (D[Proj (homogeneousSubmodule R M), -((c + 1 : ℕ) : ℤ)]).obj
        (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ)))),
      ∀ (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ Proj (homogeneousSubmodule R M))
      [IsOpenImmersion a]
      (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
      [Flat k] (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
      (eI : (pullback a).obj i.ker.sheaf
        ≅ tilde (ModuleCat.of A (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
      (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj)
        ≅ 𝟙_ _)
      (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
        (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A)),
        RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r) →
        IsOrderedConormalDeterminant i r a k sq eI eE →
        IsNodalKoszulChart c b f i hi hr hs rank κ A r a k sq eE t := by
  have hΩ := sheafifiedRelativeDifferentials_isQuasicoherent (projToSpec R M)
  have hD := exteriorPower_pullback_isQuasicoherent i (c + 1) _ _ hΩ
    (Proj.isQuasicoherent_twistingSheaf _ _)
    (ExistsUnique.exists (projectiveSpaceDifferentialTwist (c + 1) b)).choose
  obtain ⟨κ, hκ⟩ := exists_derivedHom_of_closed_charts i
    ((D[C, -1]).obj (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)))
    ((D[Proj (homogeneousSubmodule R M), -1 - c]).obj
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ))))
    (fun a τ => IsNodalKoszulMapOver c b f i hi hr hs rank hD a τ)
    (fun a τ h => ((isNodalKoszulMapOver_iff c b f i hi hr hs rank hD a τ).mp h).choose)
    (fun a τ τ' h h' => h.eq c b f i hi hr hs rank hD a τ τ' h')
    (fun a j _ τ τ' h hτ => h.restrict c b f i hi hr hs rank hD a j τ τ' hτ)
    (fun a τ h n hn => h.subsingleton_shiftedHom c b f i hi hr hs rank hD a τ n hn)
    (fun y => by
      obtain ⟨A, r, a, ha, k, hk, sq, eI, eE, t, hreg, hord, z, hz⟩ :=
        hr.exists_orderedChart i c rank (Proj.twistingSheaf (homogeneousSubmodule R M)
          (-((c + 1 : ℕ) + 1 : ℤ))) y
      obtain ⟨τ, hτ⟩ := exists_isSchemeAffineKoszulMap_of_chart c b f i hi hr hs rank hD a r k sq
        eE t hreg
      refine ⟨A, a, τ, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) z,
        (isNodalKoszulMapOver_iff c b f i hi hr hs rank hD a τ).mpr
          ⟨ha, r, k, hk, sq, eI, eE, t, hreg, hord, hτ⟩, ?_⟩
      rw [← hz, ← Scheme.Hom.comp_apply, ← sq.w, Scheme.Hom.comp_apply])
  refine ⟨κ ≫ (eqToIso (congrArg (fun j : ℤ => (D[Proj (homogeneousSubmodule R M), j]).obj
    (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ))))
      (show -((c + 1 : ℕ) : ℤ) = -1 - c by omega))).inv,
    fun A r a _ k _ sq eI eE t hreg hord => ?_⟩
  refine (isNodalKoszulChart_iff c b f i hi hr hs rank _ A r a k sq eE t).mpr ⟨hΩ, hD, ?_⟩
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine (isSchemeAffineKoszulTrace_iff_map i _ _ r a k sq _ t κ).mpr ?_
  obtain ⟨τ, hτ⟩ := exists_isSchemeAffineKoszulMap_of_chart c b f i hi hr hs rank hD a r k sq
    eE t hreg
  rw [hκ a τ ((isNodalKoszulMapOver_iff c b f i hi hr hs rank hD a τ).mpr
    ⟨inferInstance, r, k, inferInstance, sq, eI, eE, t, hreg, hord, hτ⟩)]
  exact hτ

end HodgeAtoms
