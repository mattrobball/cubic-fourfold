module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.chartExists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.differentialsQuasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.nodalKoszulMapOfRegular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.projectiveChartConormalRankGeneral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.projectiveChartRegularImmersion
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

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

/-- A projectively embedded nodal family has a map from the direct image of its shifted nodal line
to the shifted twisting sheaf that satisfies the Koszul condition on regular charts covering the
curve. -/
theorem exists_nodalKoszulMap
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f) :
    let P := Proj (homogeneousSubmodule R M)
    let p := projToSpec R M
    let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj (Spec (CommRingCat.of R)).sheaf ⟶
        P.sheaf := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
      (Spec (CommRingCat.of R)).sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules := (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
    ∃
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
      ∀ x : C, ∃
          (A : CommRingCat.{u}) (r : Fin c → A) (a : Spec A ⟶ Proj (homogeneousSubmodule R M))
          (_ : IsOpenImmersion a)
          (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
          (_ : Flat k) (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
            (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
          (eI : (pullback a).obj i.ker.sheaf
            ≅ tilde (ModuleCat.of A (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
          (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj)
            ≅ 𝟙_ _)
          (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
            (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A)),
          RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r) ∧
          IsOrderedConormalDeterminant i r a k sq eI eE ∧
          IsNodalKoszulChart c b f i hi hr hs rank κ A r a k sq eE t ∧
          ∃ y, k y = x := by
  intro P p α Ω
  have hfin : Module.Finite R M := Module.Finite.of_basis b
  have hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M) := by
    have h := TauCeti.SymmetricAlgebra.smoothOfRelativeDimension_projToSpec R b
    simpa only [Nat.card_eq_fintype_card, Fintype.card_ulift, Fintype.card_fin,
      Nat.add_sub_cancel] using h
  have hr := (projectiveChart_isRegularClosedImmersion_conormal_finiteLocallyFree f
    (projToSpec R M) (c + 1) hs i hi).1
  have rank := projectiveChart_conormal_finiteLocallyFreeOfRank_general f (projToSpec R M) (c + 1)
    hs i hi (Nat.succ_pos c)
  have hΩ := sheafifiedRelativeDifferentials_isQuasicoherent (projToSpec R M)
  have hD := exteriorPower_pullback_isQuasicoherent i (c + 1) _ _ hΩ
    (Proj.isQuasicoherent_twistingSheaf _ _)
    (ExistsUnique.exists (projectiveSpaceDifferentialTwist (c + 1) b)).choose
  obtain ⟨κ, hκ⟩ := exists_nodalKoszulMap_of_regular c b f i hi hr hs rank
  refine ⟨hr, hs, rank, hΩ, hD, κ, fun x => ?_⟩
  obtain ⟨A, r, a, ha, k, hk, sq, eI, eE, t, hreg, hord, y, hy⟩ :=
    hr.exists_orderedChart i c rank (Proj.twistingSheaf (homogeneousSubmodule R M)
      (-((c + 1 : ℕ) + 1 : ℤ))) x
  exact ⟨A, r, a, ha, k, hk, sq, eI, eE, t, hreg, hord,
    hκ A r a k sq eI eE t hreg hord, y, hy⟩

end HodgeAtoms
