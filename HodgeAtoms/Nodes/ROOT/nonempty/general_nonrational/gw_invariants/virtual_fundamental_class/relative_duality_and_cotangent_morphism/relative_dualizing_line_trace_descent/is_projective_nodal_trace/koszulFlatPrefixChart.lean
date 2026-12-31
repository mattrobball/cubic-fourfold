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
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.BaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulOverRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulFrameRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.api
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.flatPrefixesAway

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

set_option quotPrecheck false
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "DualizingLine[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)

local notation "D[" X ", " j "]" => DerivedCategory.singleFunctor (Scheme.Modules X) j

/-- A chart with the Koszul formula can be shrunk around a point so that all initial segments of
the sequence have flat quotients over the base. -/
theorem exists_flatPrefixes_chart {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (κ : R[i].obj ((D[C, -1]).obj DualizingLine[f]) ⟶
      (D[Proj (homogeneousSubmodule R M), -((c + 1 : ℕ) : ℤ)]).obj
        (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ))))
    {A : CommRingCat.{u}} (a : Spec A ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a]
    (r : Fin c → A)
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C) [Flat k]
    (sqk : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (eI : (pullback a).obj i.ker.sheaf ≅ tilde (ModuleCat.of A
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
    (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
      (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A))
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r))
    (hord : IsOrderedConormalDeterminant i r a k sqk eI eE)
    (hch : IsNodalKoszulChart c b f i hi hr hs rank κ A r a k sqk eE t)
    (y : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) :
    ∃ (A₁ : CommRingCat.{u}) (j : Spec A₁ ⟶ Spec A) (_ : IsOpenImmersion j)
      (_ : ∃ z, (j ≫ a) z = i (k y)) (r₁ : Fin c → A₁)
      (k₁ : Spec (CommRingCat.of (A₁ ⧸ Ideal.span (Set.range (dotProductEquiv A₁ (Fin c) r₁)))) ⟶ C)
      (_ : Flat k₁)
      (sq₁ : IsPullback k₁ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
        (Ideal.span (Set.range (dotProductEquiv A₁ (Fin c) r₁)))))) i (j ≫ a))
      (eI₁ : (pullback (j ≫ a)).obj i.ker.sheaf ≅ tilde (ModuleCat.of A₁
        (Ideal.span (Set.range (dotProductEquiv A₁ (Fin c) r₁)))))
      (eE₁ : (pullback k₁).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
      (t₁ : (pullback (j ≫ a)).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
        (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A₁ A₁)),
      RingTheory.Sequence.IsWeaklyRegular A₁ (List.ofFn r₁) ∧
      IsOrderedConormalDeterminant i r₁ (j ≫ a) k₁ sq₁ eI₁ eE₁ ∧
      IsNodalKoszulChart c b f i hi hr hs rank κ A₁ r₁ (j ≫ a) k₁ sq₁ eE₁ t₁ ∧
      ∃ (ρ : R →+* A₁) (_ : (j ≫ a) ≫ projToSpec R M = Spec.map (CommRingCat.ofHom ρ)),
        ∀ l ≤ c, ((Ideal.Quotient.mk (Ideal.ofList ((List.ofFn r₁).take l))).comp ρ).Flat := by
  have hsp : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) = Ideal.ofList (List.ofFn r) :=
    koszulSequenceIdeal_eq_functionalRange A r
  obtain ⟨ρ, hρ⟩ : ∃ ρ : R →+* A, a ≫ projToSpec R M = Spec.map (CommRingCat.ofHom ρ) :=
    ⟨(Spec.preimage (a ≫ projToSpec R M)).hom, by simp⟩
  have hsm : Smooth (Spec.map (CommRingCat.ofHom ρ)) := by
    have : Smooth (projToSpec R M) := hs.smooth
    rw [← hρ]
    infer_instance
  have hfl : ((Ideal.Quotient.mk (Ideal.ofList (List.ofFn r))).comp ρ).Flat := by
    rw [← hsp]
    have h1 : Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (Ideal.span (Set.range
        (dotProductEquiv A (Fin c) r)))).comp ρ)) = k ≫ f := by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, ← hρ, ← Category.assoc, ← sqk.w, Category.assoc, hi]
    have h2 : Flat (Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (Ideal.span (Set.range
        (dotProductEquiv A (Fin c) r)))).comp ρ))) := by
      rw [h1]
      infer_instance
    exact Flat.SpecMap_iff.mp h2
  let P := (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range
    (dotProductEquiv A (Fin c) r))))) y).asIdeal
  have hPr : P.IsPrime := (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range
    (dotProductEquiv A (Fin c) r))))) y).isPrime
  have hP : ∀ l, r l ∈ P := by
    intro l
    change (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) (r l) ∈ y.asIdeal
    have : r l ∈ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) := by
      rw [hsp]
      exact Ideal.subset_span (by simp [List.mem_ofFn])
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr this]
    exact zero_mem _
  obtain ⟨s, hsP, hreg₁, hfl₁⟩ := exists_away_weaklyRegular_flatPrefixes ρ hsm r hreg hfl P hP
  let φ : A →+* Localization.Away s := algebraMap A (Localization.Away s)
  have hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) := inferInstance
  have hs' := span_range_dotProductEquiv_comp φ r
  have hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv (Localization.Away s) (Fin c) (φ ∘ r)))).comap φ := by
    rw [hs']
    exact Ideal.le_comap_map
  have sq0 := isPullback_specMap_quotientMap φ _ _ hs' hI
  have hg : IsOpenImmersion (Spec.map (CommRingCat.ofHom (Ideal.quotientMap
      (Ideal.span (Set.range (dotProductEquiv (Localization.Away s) (Fin c) (φ ∘ r)))) φ hI))) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq0.flip hopen
  have sq' := sq0.paste_horiz sqk
  obtain ⟨eI', hord'⟩ := hord.restrict i φ r hI a k sqk sq' eI eE
  obtain ⟨hΩ, hD, htr⟩ := (isNodalKoszulChart_iff c b f i hi hr hs rank κ A r a k sqk eE t).mp hch
  have htr' := IsSchemeAffineKoszulTrace.restrict i _ _ _ φ r hI a k sqk sq' _ t hreg htr
  have he := nodalKoszulFrame_restrict c b f i hi hr hs rank φ r hI a k sqk sq' eE t hD
  have htr'' := (congrArg (fun ℓ => IsSchemeAffineKoszulTrace i _ _ _ (φ ∘ r)
    (Spec.map (CommRingCat.ofHom φ) ≫ a) _ sq' ℓ (targetFrameRestrict _ a t)) he).mpr htr'
  have hz : ∃ z, (Spec.map (CommRingCat.ofHom φ) ≫ a) z = i (k y) := by
    have : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range
        (dotProductEquiv A (Fin c) r))))) y ∈ Set.range (Spec.map (CommRingCat.ofHom φ)) := by
      have h3 := PrimeSpectrum.localization_away_comap_range (Localization.Away s) s
      exact (Set.ext_iff.mp h3 _).mpr hsP
    obtain ⟨z, hz⟩ := this
    exact ⟨z, by rw [Scheme.Hom.comp_apply, hz, ← Scheme.Hom.comp_apply, ← sqk.w, Scheme.Hom.comp_apply]⟩
  exact ⟨CommRingCat.of (Localization.Away s), Spec.map (CommRingCat.ofHom φ), hopen, hz, φ ∘ r, _,
    inferInstance, sq', eI', pullbackFrameRestrict _ k eE, targetFrameRestrict _ a t, hreg₁, hord',
    (isNodalKoszulChart_iff c b f i hi hr hs rank κ (CommRingCat.of (Localization.Away s)) (φ ∘ r)
      (Spec.map (CommRingCat.ofHom φ) ≫ a) _ sq' _ _).mpr ⟨hΩ, hD, htr''⟩,
    φ.comp ρ, by rw [Category.assoc, hρ, CommRingCat.ofHom_comp ρ φ, Spec.map_comp], hfl₁⟩

end HodgeAtoms
