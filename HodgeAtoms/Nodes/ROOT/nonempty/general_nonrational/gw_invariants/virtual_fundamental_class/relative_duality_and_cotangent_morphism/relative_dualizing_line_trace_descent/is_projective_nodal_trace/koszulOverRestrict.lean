module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulFrameRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.restrict
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange
import StacksFrontier.AlgebraicGeometry.Flatness.QuotientBaseChange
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

/-- The ideal of the image sequence is the extended ideal. -/
theorem span_range_dotProductEquiv_comp {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    {c : ℕ} (r : Fin c → A) :
    Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ ∘ r))) =
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))).map φ := by
  rw [koszulSequenceIdeal_eq_functionalRange, koszulSequenceIdeal_eq_functionalRange]
  simp only [Ideal.map_ofList, List.map_ofFn]

/-- The square of affine schemes of a quotient ring and its base change, for a second ideal equal
to the extended one. -/
theorem isPullback_specMap_quotientMap {A A' : Type u} [CommRing A] [CommRing A'] (φ : A →+* A')
    (I : Ideal A) (I' : Ideal A') (h : I' = I.map φ) (hI : I ≤ I'.comap φ) :
    IsPullback (Spec.map (CommRingCat.ofHom (Ideal.quotientMap I' φ hI)))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I')))
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) (Spec.map (CommRingCat.ofHom φ)) := by
  subst h
  exact (Stacks.Flatness.isPullback_SpecMap_quotient (CommRingCat.ofHom φ) I).flip

/-- The Koszul condition over an affine open restricts to smaller affine opens. -/
theorem IsNodalKoszulOver.restrict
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
    (h : IsNodalKoszulOver c b f i hi hr hs rank κ a)
    {A' : CommRingCat.{u}} (j : Spec A' ⟶ Spec A) [IsOpenImmersion j] :
    IsNodalKoszulOver c b f i hi hr hs rank κ (j ≫ a) := by
  obtain ⟨r, k, hk, sq, eI, eE, t, hreg, hord, h⟩ := h.exists_chart
  obtain ⟨φ, rfl⟩ := Spec.map_surjective j
  have hs' := span_range_dotProductEquiv_comp φ.hom r
  have hI : Ideal.span (Set.range (dotProductEquiv A (Fin c) r)) ≤
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ.hom ∘ r)))).comap φ.hom := by
    rw [hs']
    exact Ideal.le_comap_map
  have sq0 := isPullback_specMap_quotientMap φ.hom _ _ hs' hI
  have hopen : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ.hom)) := ‹IsOpenImmersion (Spec.map φ)›
  have hg : IsOpenImmersion (Spec.map (CommRingCat.ofHom (Ideal.quotientMap
      (Ideal.span (Set.range (dotProductEquiv A' (Fin c) (φ.hom ∘ r)))) φ.hom hI))) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq0.flip hopen
  have sq' := sq0.paste_horiz sq
  have hflat : φ.hom.Flat := Flat.SpecMap_iff.mp (inferInstance : Flat (Spec.map φ))
  have hreg' := Stacks.AlgebraicGeometry.isWeaklyRegular_ofFn_map_of_flat φ.hom hflat r hreg
  obtain ⟨eI', hord'⟩ := hord.restrict i φ.hom r hI a k sq sq' eI eE
  obtain ⟨hΩ, hD, htr⟩ := (isNodalKoszulChart_iff c b f i hi hr hs rank κ A r a k sq eE t).mp h
  have htr' := IsSchemeAffineKoszulTrace.restrict i _ _ _ φ.hom r hI a k sq sq' _ t hreg htr
  have he := nodalKoszulFrame_restrict c b f i hi hr hs rank φ.hom r hI a k sq sq' eE t hD
  have htr'' := (congrArg (fun ℓ => IsSchemeAffineKoszulTrace i _ _ _ (φ.hom ∘ r)
    (Spec.map (CommRingCat.ofHom φ.hom) ≫ a) _ sq' ℓ (targetFrameRestrict _ a t)) he).mpr htr'
  exact IsNodalKoszulOver.of_chart c b f i hi hr hs rank κ (Spec.map φ ≫ a) (φ.hom ∘ r) _ sq' eI'
    (pullbackFrameRestrict _ k eE) (targetFrameRestrict _ a t) hreg' hord'
    ((isNodalKoszulChart_iff c b f i hi hr hs rank κ A' (φ.hom ∘ r) (Spec.map φ ≫ a) _ sq' _ _).mpr
      ⟨hΩ, hD, htr''⟩)

end HodgeAtoms
