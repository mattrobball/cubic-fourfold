module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulMapOver
public import Mathlib.CategoryTheory.Shift.ShiftedHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulMapOver.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulMapOverFrame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulFrameRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulOverRestrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.chartMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.baseChangeIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.extVanishingChart
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.RegularOpenIndependence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (derivedPushforwardBaseChange pullback pushforward)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "α[" f "]" =>
  @Functor.totalLeftDerivedCounit _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose
set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
set_option quotPrecheck false in
local notation "β[" f "]" => Scheme.Modules.rightDerivedPushforwardUnit f

local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
local notation "K[" X ", " n "]" => CochainComplex.singleFunctor (Scheme.Modules X) n

/-- Two maps on an affine open that satisfy the Koszul condition are equal. -/
theorem IsNodalKoszulMapOver.eq
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (hD : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj (((PresheafOfModules.sheafification (𝟙 (Proj (homogeneousSubmodule R M)).ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (projToSpec R M).base).homEquiv
          (Spec (CommRingCat.of R)).sheaf (Proj (homogeneousSubmodule R M)).sheaf).symm
            ⟨(projToSpec R M).c⟩).hom)) : (Proj (homogeneousSubmodule R M)).Modules))).IsQuasicoherent)
    {A : CommRingCat.{u}} (a : Spec A ⟶ Proj (homogeneousSubmodule R M))
    (τ τ' : L[a].obj (R[i].obj ((D[C, -1]).obj (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)))) ⟶
      L[a].obj ((D[Proj (homogeneousSubmodule R M), -1 - c]).obj
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ)))))
    (h : IsNodalKoszulMapOver c b f i hi hr hs rank hD a τ) (h' : IsNodalKoszulMapOver c b f i hi hr hs rank hD a τ') : τ = τ' := by
  obtain ⟨ha, r, k, hk, sq, eI, eE, t, hreg, hord, h1⟩ :=
    (isNodalKoszulMapOver_iff c b f i hi hr hs rank hD a τ).mp h
  have h2 := h'.frame c b f i hi hr hs rank hD a τ' r k sq eI eE t hreg hord
  exact (IsSchemeAffineKoszulMap.existsUnique i _ _ r a k sq _ t hreg
    (isSchemeAffineBaseChangeMap_isIso i _ r a k sq _)).unique h1 h2

/-- On a regular chart with its ordered frame there is a map with the Koszul condition. -/
theorem exists_isSchemeAffineKoszulMap_of_chart
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (hD : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj (((PresheafOfModules.sheafification (𝟙 (Proj (homogeneousSubmodule R M)).ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (projToSpec R M).base).homEquiv
          (Spec (CommRingCat.of R)).sheaf (Proj (homogeneousSubmodule R M)).sheaf).symm
            ⟨(projToSpec R M).c⟩).hom)) : (Proj (homogeneousSubmodule R M)).Modules))).IsQuasicoherent)
    {A : CommRingCat.{u}} (a : Spec A ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a]
    (r : Fin c → A)
    (k : Spec (CommRingCat.of (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))) ⟶ C)
    [Flat k] (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M)
      (-((c + 1 : ℕ) + 1 : ℤ))) ≅ tilde (ModuleCat.of A A))
    (hreg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn r)) :
    ∃ τ, IsSchemeAffineKoszulMap i (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f))
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ))) r a k sq
      (nodalKoszulFrame c b f i hi hr hs rank A r a k sq eE t hD) t τ :=
  (IsSchemeAffineKoszulMap.existsUnique i _ _ r a k sq _ t hreg
    (isSchemeAffineBaseChangeMap_isIso i _ r a k sq _)).exists

/-- On an affine open with a map that satisfies the Koszul condition there are no maps of negative
degree. -/
theorem IsNodalKoszulMapOver.subsingleton_shiftedHom
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (hD : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj (((PresheafOfModules.sheafification (𝟙 (Proj (homogeneousSubmodule R M)).ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (projToSpec R M).base).homEquiv
          (Spec (CommRingCat.of R)).sheaf (Proj (homogeneousSubmodule R M)).sheaf).symm
            ⟨(projToSpec R M).c⟩).hom)) : (Proj (homogeneousSubmodule R M)).Modules))).IsQuasicoherent)
    {A : CommRingCat.{u}} (a : Spec A ⟶ Proj (homogeneousSubmodule R M))
    (τ : L[a].obj (R[i].obj ((D[C, -1]).obj (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)))) ⟶
      L[a].obj ((D[Proj (homogeneousSubmodule R M), -1 - c]).obj
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ)))))
    (h : IsNodalKoszulMapOver c b f i hi hr hs rank hD a τ) (n : ℤ) (hn : n < 0) :
    Subsingleton (ShiftedHom (L[a].obj (R[i].obj ((D[C, -1]).obj (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)))))
      (L[a].obj ((D[Proj (homogeneousSubmodule R M), -1 - c]).obj
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ))))) n) := by
  obtain ⟨ha, r, k, hk, sq, eI, eE, t, hreg, hord, h1⟩ :=
    (isNodalKoszulMapOver_iff c b f i hi hr hs rank hD a τ).mp h
  exact subsingleton_shiftedHom_of_chart i _ _ r a k sq
    (nodalKoszulFrame c b f i hi hr hs rank A r a k sq eE t hD) t hreg n hn

/-- The Koszul condition for a map on an affine open restricts to smaller affine opens. -/
theorem IsNodalKoszulMapOver.restrict
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
    {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
    (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
    (hi : i ≫ projToSpec R M = f)
    (hr : IsRegularClosedImmersion i) (hs : SmoothOfRelativeDimension (c + 1) (projToSpec R M))
    (rank : ∀ x : C, ∃ U : C.Opens, x ∈ U ∧
      Nonempty (SheafOfModules.free (R := C.ringCatSheaf.over U) (ULift.{u} (Fin c)) ≅
        i.conormal.obj.over U))
    (hD : ((SheafOfModules.exteriorPower C.sheaf (c + 1)).obj ((pullback i).obj (((PresheafOfModules.sheafification (𝟙 (Proj (homogeneousSubmodule R M)).ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (projToSpec R M).base).homEquiv
          (Spec (CommRingCat.of R)).sheaf (Proj (homogeneousSubmodule R M)).sheaf).symm
            ⟨(projToSpec R M).c⟩).hom)) : (Proj (homogeneousSubmodule R M)).Modules))).IsQuasicoherent)
    {A : CommRingCat.{u}} (a : Spec A ⟶ Proj (homogeneousSubmodule R M))
    {A' : CommRingCat.{u}} (j : Spec A' ⟶ Spec A) [IsOpenImmersion j]
    (τ : L[a].obj (R[i].obj ((D[C, -1]).obj (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)))) ⟶
      L[a].obj ((D[Proj (homogeneousSubmodule R M), -1 - c]).obj
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ)))))
    (τ' : L[j ≫ a].obj (R[i].obj ((D[C, -1]).obj (schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)))) ⟶
      L[j ≫ a].obj ((D[Proj (homogeneousSubmodule R M), -1 - c]).obj
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-((c + 1 : ℕ) + 1 : ℤ)))))
    (h : IsNodalKoszulMapOver c b f i hi hr hs rank hD a τ)
    (hτ : L[j].map τ ≫ (Scheme.Modules.derivedPullbackComp j a).hom.app _ =
      (Scheme.Modules.derivedPullbackComp j a).hom.app _ ≫ τ') :
    IsNodalKoszulMapOver c b f i hi hr hs rank hD (j ≫ a) τ' := by
  obtain ⟨ha, r, k, hk, sq, eI, eE, t, hreg, hord, h⟩ :=
    (isNodalKoszulMapOver_iff c b f i hi hr hs rank hD a τ).mp h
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
  have h' := IsSchemeAffineKoszulMap.restrict i _ _ φ.hom r hI a k sq _ t sq' hreg τ τ' hτ h
  have he := nodalKoszulFrame_restrict c b f i hi hr hs rank φ.hom r hI a k sq sq' eE t hD
  have h' := (congrArg (fun ℓ => IsSchemeAffineKoszulMap i _ _ (φ.hom ∘ r)
    (Spec.map (CommRingCat.ofHom φ.hom) ≫ a) _ sq' ℓ (targetFrameRestrict _ a t) τ') he).mpr h'
  exact (isNodalKoszulMapOver_iff c b f i hi hr hs rank hD (Spec.map φ ≫ a) τ').mpr
    ⟨inferInstance, φ.hom ∘ r, _, inferInstance, sq', eI', pullbackFrameRestrict _ k eE,
      targetFrameRestrict _ a t, hreg', hord', h'⟩

end HodgeAtoms
