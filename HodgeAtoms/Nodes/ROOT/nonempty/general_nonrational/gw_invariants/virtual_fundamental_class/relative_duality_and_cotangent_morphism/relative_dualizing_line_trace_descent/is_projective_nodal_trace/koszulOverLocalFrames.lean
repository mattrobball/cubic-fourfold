module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.differentialsQuasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulFrameRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulOverRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.RegularOpenIndependence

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

/-- The Koszul condition over an affine open, for a fixed regular sequence and fixed frames, holds
if near every point of the curve it holds over a smaller affine open for all regular frames. -/
theorem IsNodalKoszulChart.of_local_frames
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (κ : R[i].obj ((D[C, -1]).obj (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f))) ⟶
      (D[Proj (homogeneousSubmodule R M), -((c + 1 : ℕ) : ℤ)]).obj
        (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ))))
    {A : CommRingCat.{u}} (a : Spec A ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a]
    (r : Fin c → A)
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    [Flat k] (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (eI : (pullback a).obj i.ker.sheaf
      ≅ tilde (ModuleCat.of A (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
    (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
      (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A))
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (hord : IsOrderedConormalDeterminant i r a k sq eI eE)
    (h : ∀ y, ∃ (A' : CommRingCat.{u}) (j : Spec A' ⟶ Spec A) (_ : IsOpenImmersion j)
      (z : Spec A'), a (j z) = i (k y) ∧ ∀ (r' : Fin c → A')
        (k' : Spec (CommRingCat.of (A' ⧸ Ideal.span (Set.range (dotProductEquiv A' (Fin c) r')))) ⟶ C)
        [Flat k'] (sq' : IsPullback k' (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
          (Ideal.span (Set.range (dotProductEquiv A' (Fin c) r')))))) i (j ≫ a))
        (eI' : (pullback (j ≫ a)).obj i.ker.sheaf
          ≅ tilde (ModuleCat.of A' (Ideal.span (Set.range (dotProductEquiv A' (Fin c) r')))))
        (eE' : (pullback k').obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
        (t' : (pullback (j ≫ a)).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
          (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A' A')),
        RingTheory.Sequence.IsWeaklyRegular A' (List.ofFn r') →
        IsOrderedConormalDeterminant i r' (j ≫ a) k' sq' eI' eE' →
        IsNodalKoszulChart c b f i hi hr hs rank κ A' r' (j ≫ a) k' sq' eE' t') :
    IsNodalKoszulChart c b f i hi hr hs rank κ A r a k sq eE t := by
  have hΩ := sheafifiedRelativeDifferentials_isQuasicoherent (projToSpec R M)
  have hD := exteriorPower_pullback_isQuasicoherent i (c + 1) _ _ hΩ
    (Proj.isQuasicoherent_twistingSheaf _ _)
    (ExistsUnique.exists (projectiveSpaceDifferentialTwist (c + 1) b)).choose
  refine (isNodalKoszulChart_iff c b f i hi hr hs rank κ A r a k sq eE t).mpr ⟨hΩ, hD, ?_⟩
  refine IsSchemeAffineKoszulTrace.of_local i _ _ _ r a k sq _ t hreg (fun y => ?_)
  obtain ⟨A', j, hj, z, hz, hall⟩ := h y
  obtain ⟨φ, rfl⟩ := Spec.map_surjective j
  have hs' := span_range_dotProductEquiv_comp φ.hom r
  have hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ.hom ∘ r)))).comap φ.hom := by
    rw [hs']
    exact Ideal.le_comap_map
  have sq0 := isPullback_specMap_quotientMap φ.hom _ _ hs' hI
  have hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.hom)) := hj
  have hg : IsOpenImmersion (Spec.map (CommRingCat.ofHom (Ideal.quotientMap
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ.hom ∘ r)))) φ.hom hI))) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq0.flip hopen
  have sq' := sq0.paste_horiz sq
  have hflat : φ.hom.Flat := Flat.SpecMap_iff.mp (inferInstance : Flat (Spec.map φ))
  have hreg' := Stacks.AlgebraicGeometry.isWeaklyRegular_ofFn_map_of_flat φ.hom hflat r hreg
  obtain ⟨eI', hord'⟩ := hord.restrict i φ.hom r hI a k sq sq' eI eE
  have hchart := hall (φ.hom ∘ r) _ sq' eI' (pullbackFrameRestrict _ k eE)
    (targetFrameRestrict _ a t) hreg' hord'
  obtain ⟨-, hD', htr⟩ := (isNodalKoszulChart_iff c b f i hi hr hs rank κ A' (φ.hom ∘ r)
    (Spec.map φ ≫ a) _ sq' _ _).mp hchart
  have he := nodalKoszulFrame_restrict c b f i hi hr hs rank φ.hom r hI a k sq sq' eE t hD
  have htr' := (congrArg (fun ℓ => IsSchemeAffineKoszulTrace i _ _ _ (φ.hom ∘ r)
    (Spec.map (CommRingCat.ofHom φ.hom) ≫ a) _ sq' ℓ (targetFrameRestrict _ a t)) he).mp htr
  refine ⟨A', inferInstance, φ.hom, hopen, hI, sq', ⟨z, ?_⟩, htr'⟩
  apply a.isOpenEmbedding.injective
  have hw := congrArg (fun q => q y) sq.w
  simp only [Scheme.Hom.comp_apply] at hw
  exact hz.trans hw

end HodgeAtoms
