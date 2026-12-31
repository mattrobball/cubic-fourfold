module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.RingTheory.Spectrum.Prime.IsomorphismLocus
public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- Local basis neighborhoods over an integral fiber have a common principal neighborhood below. -/
@[blueprint "finite_inertia_of_separated.affine_finite_etale_local_target_basis_spread_from_local"]
theorem affine_finite_etale_local_target_basis_spread_from_local
    {U R : Scheme.{u}} [IsAffine U] [IsAffine R]
    {s t : R ⟶ U}
    (hInt : (RingHom.eqLocus (s.appTop).hom (t.appTop).hom).subtype.IsIntegral)
    (p : PrimeSpectrum (RingHom.eqLocus (s.appTop).hom (t.appTop).hom))
    (d : ℕ) (hd : 0 < d) (a : Fin d → Γ(U, ⊤))
    (hLocal : ∀ p₀ : PrimeSpectrum Γ(U, ⊤),
      PrimeSpectrum.comap (RingHom.eqLocus (s.appTop).hom (t.appTop).hom).subtype p₀ = p →
      ∃ (g : Γ(U, ⊤)) (_ : g ∉ p₀.asIdeal),
        let Ag := Localization.Away g
        let Bg := Localization.Away ((s.appTop).hom g)
        let σg : Ag →+* Bg := IsLocalization.map Bg (s.appTop).hom
          (show Submonoid.powers g ≤
              Submonoid.comap (s.appTop).hom (Submonoid.powers ((s.appTop).hom g)) from
            Submonoid.powers_le.mpr (Submonoid.mem_powers ((s.appTop).hom g)))
        letI : Algebra Ag Bg := σg.toAlgebra
        let v : Fin d → Bg := fun i => algebraMap Γ(R, ⊤) Bg ((t.appTop).hom (a i))
        LinearIndependent Ag v ∧ Submodule.span Ag (Set.range v) = ⊤) :
    ∃ (f : RingHom.eqLocus (s.appTop).hom (t.appTop).hom)
      (_ : f ∉ p.asIdeal),
      let Af := Localization.Away (f : Γ(U, ⊤))
      let Bf := Localization.Away ((s.appTop).hom (f : Γ(U, ⊤)))
      let σf : Af →+* Bf := IsLocalization.map Bf (s.appTop).hom
        (show Submonoid.powers (f : Γ(U, ⊤)) ≤
            Submonoid.comap (s.appTop).hom (Submonoid.powers ((s.appTop).hom (f : Γ(U, ⊤)))) from
          Submonoid.powers_le.mpr (Submonoid.mem_powers ((s.appTop).hom (f : Γ(U, ⊤)))))
      letI : Algebra Af Bf := σf.toAlgebra
      let v : Fin d → Bf := fun i => algebraMap Γ(R, ⊤) Bf ((t.appTop).hom (a i))
      LinearIndependent Af v ∧ Submodule.span Af (Set.range v) = ⊤ := by
  have hclosed : IsClosedMap (PrimeSpectrum.comap
      (RingHom.eqLocus (s.appTop).hom (t.appTop).hom).subtype) :=
    PrimeSpectrum.isClosedMap_comap_of_isIntegral
      (RingHom.eqLocus (s.appTop).hom (t.appTop).hom).subtype hInt
  let C := RingHom.eqLocus (s.appTop).hom (t.appTop).hom
  let A := Γ(U, ⊤)
  let B := Γ(R, ⊤)
  let α : A →+* B := (s.appTop).hom
  let β : A →+* B := (t.appTop).hom
  let qmap : PrimeSpectrum A → PrimeSpectrum C := PrimeSpectrum.comap C.subtype
  letI : Algebra A B := α.toAlgebra
  have hα : α = algebraMap A B := rfl
  let v₀ : Fin d → B := fun i => β (a i)
  let F : (Fin d →₀ A) →ₗ[A] B := Finsupp.linearCombination A v₀
  let Good : Set A := {g |
    let Ag := Localization.Away g
    let Bg := Localization.Away (α g)
    let σg : Ag →+* Bg := IsLocalization.map Bg α
      (show Submonoid.powers g ≤
          Submonoid.comap α (Submonoid.powers (α g)) from
        Submonoid.powers_le.mpr (Submonoid.mem_powers (α g)))
    letI : Algebra Ag Bg := σg.toAlgebra
    let v : Fin d → Bg := fun i => algebraMap B Bg (β (a i))
    LinearIndependent Ag v ∧ Submodule.span Ag (Set.range v) = ⊤}
  let W : Set (PrimeSpectrum A) := ⋃ g : {g : A // g ∈ Good},
    PrimeSpectrum.basicOpen g.1
  have hWopen : IsOpen W := isOpen_iUnion fun g => PrimeSpectrum.isOpen_basicOpen
  have hFiber : ∀ q : PrimeSpectrum A, qmap q = p → q ∈ W := by
    intro q hq
    obtain ⟨g, hg, hBasis⟩ := hLocal q hq
    apply Set.mem_iUnion.mpr
    refine ⟨⟨g, hBasis⟩, ?_⟩
    exact (PrimeSpectrum.mem_basicOpen g q).2 hg
  have hImage : IsClosed (qmap '' Wᶜ) := hclosed Wᶜ hWopen.isClosed_compl
  let O : Set (PrimeSpectrum C) := (qmap '' Wᶜ)ᶜ
  have hpO : p ∈ O := by
    have hpImage : p ∉ qmap '' Wᶜ := by
      rintro ⟨q, hq, hqp⟩
      exact hq (hFiber q hqp)
    simpa [O] using hpImage
  have hOopen : IsOpen O := hImage.isOpen_compl
  obtain ⟨_, ⟨f, rfl⟩, hpD, hDsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hpO hOopen
  have hpre : ∀ q : PrimeSpectrum A, q ∈ PrimeSpectrum.basicOpen ((f : C) : A) → q ∈ W := by
    intro q hq
    by_contra hqW
    have hqImage : qmap q ∈ qmap '' Wᶜ := ⟨q, hqW, rfl⟩
    have hqD : qmap q ∈ PrimeSpectrum.basicOpen f := by
      apply (PrimeSpectrum.mem_basicOpen f (qmap q)).2
      simpa [qmap, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap] using
        (PrimeSpectrum.mem_basicOpen ((f : C) : A) q).mp hq
    have hqO : qmap q ∈ O := hDsub hqD
    have hqNotImage : qmap q ∉ qmap '' Wᶜ := by simpa [O] using hqO
    exact hqNotImage hqImage
  have hGoodIso : ∀ g : A, g ∈ Good →
      Function.Bijective (LocalizedModule.map (Submonoid.powers g) F) := by
    intro g hg
    let Ag := Localization.Away g
    let Bg := Localization.Away (α g)
    let σg : Ag →+* Bg := IsLocalization.map Bg α
      (show Submonoid.powers g ≤ Submonoid.comap α (Submonoid.powers (α g)) from
        Submonoid.powers_le.mpr (Submonoid.mem_powers (α g)))
    letI : Algebra Ag Bg := σg.toAlgebra
    letI : Algebra A Bg := (σg.comp (algebraMap A Ag)).toAlgebra
    letI : SMul Ag Bg := (inferInstance : Algebra Ag Bg).toSMul
    letI : SMul A Bg := (inferInstance : Algebra A Bg).toSMul
    letI : SMul B Bg := (inferInstance : Algebra B Bg).toSMul
    letI : Module A Bg := (inferInstance : Algebra A Bg).toModule
    letI : IsScalarTower A Ag Bg := IsScalarTower.of_algebraMap_eq' rfl
    have hTower : algebraMap A Bg = (algebraMap B Bg).comp α := by
      change (σg.comp (algebraMap A Ag)) = (algebraMap B Bg).comp α
      exact IsLocalization.map_comp
        (show Submonoid.powers g ≤ Submonoid.comap α (Submonoid.powers (α g)) from
          Submonoid.powers_le.mpr (Submonoid.mem_powers (α g)))
    letI : IsScalarTower A B Bg := IsScalarTower.of_algebraMap_eq' hTower
    let μg : B →ₗ[A] Bg := (IsScalarTower.toAlgHom A B Bg).toLinearMap
    let g₁ : (Fin d →₀ A) →ₗ[A] (Fin d →₀ Ag) :=
      Finsupp.mapRange.linearMap (Algebra.linearMap A Ag)
    haveI : IsLocalizedModule (Submonoid.powers g) g₁ := by
      dsimp [g₁]
      infer_instance
    haveI : IsLocalizedModule (Submonoid.powers g) μg := by
      dsimp [μg]
      rw [isLocalizedModule_iff_isLocalization]
      simpa [Algebra.algebraMapSubmonoid, hα] using
        (inferInstance : IsLocalization (Submonoid.powers (α g)) Bg)
    let vg : Fin d → Bg := fun i => algebraMap B Bg (β (a i))
    have hBasis : LinearIndependent Ag vg ∧ Submodule.span Ag (Set.range vg) = ⊤ := by
      simpa [Good, Ag, Bg, σg, vg, α, β, Function.comp_def] using hg
    have hLI : LinearIndependent Ag (μg ∘ v₀) := by
      change LinearIndependent Ag (fun i => algebraMap B Bg (β (a i)))
      exact hBasis.1
    have hSpan : Submodule.span Ag (Set.range (μg ∘ v₀)) = ⊤ := by
      change Submodule.span Ag (Set.range (fun i => algebraMap B Bg (β (a i))) ) = ⊤
      exact hBasis.2
    have hLinearCombination :
        Function.Bijective (Finsupp.linearCombination Ag (μg ∘ v₀)) := by
      refine ⟨LinearIndependent.finsuppLinearCombination_injective hLI, ?_⟩
      rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
      exact hSpan
    have hMapEq : IsLocalizedModule.map (Submonoid.powers g) g₁ μg F =
        (Finsupp.linearCombination Ag (μg ∘ v₀)).restrictScalars A := by
      dsimp [F, g₁]
      exact IsLocalizedModule.map_linearCombination (Submonoid.powers g) Ag μg
    have hMap : Function.Bijective (IsLocalizedModule.map (Submonoid.powers g) g₁ μg F) := by
      rw [hMapEq]
      exact hLinearCombination
    exact (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective g₁ μg).mp hMap
  have hWiso : W ⊆ F.isoLocus := by
    intro q hq
    rcases Set.mem_iUnion.mp hq with ⟨g, hqg⟩
    have hsubset : (PrimeSpectrum.basicOpen (g.1 : A) : Set (PrimeSpectrum A)) ⊆ F.isoLocus :=
      (LinearMap.basicOpen_subset_isoLocus_iff F g.1).2 (hGoodIso g.1 g.2)
    exact hsubset hqg
  have hD : (PrimeSpectrum.basicOpen ((f : C) : A) : Set (PrimeSpectrum A)) ⊆ F.isoLocus := by
    intro q hq
    exact hWiso (hpre q hq)
  have hGlobal : Function.Bijective
      (LocalizedModule.map (Submonoid.powers ((f : C) : A)) F) :=
    (LinearMap.basicOpen_subset_isoLocus_iff F ((f : C) : A)).mp hD
  refine ⟨f, (PrimeSpectrum.mem_basicOpen f p).mp hpD, ?_⟩
  let Af := Localization.Away ((f : C) : A)
  let Bf := Localization.Away (α ((f : C) : A))
  let σf : Af →+* Bf := IsLocalization.map Bf α
    (show Submonoid.powers ((f : C) : A) ≤
        Submonoid.comap α (Submonoid.powers (α ((f : C) : A))) from
      Submonoid.powers_le.mpr (Submonoid.mem_powers (α ((f : C) : A))))
  letI : Algebra Af Bf := σf.toAlgebra
  letI : Algebra A Bf := (σf.comp (algebraMap A Af)).toAlgebra
  letI : SMul Af Bf := (inferInstance : Algebra Af Bf).toSMul
  letI : SMul A Bf := (inferInstance : Algebra A Bf).toSMul
  letI : SMul B Bf := (inferInstance : Algebra B Bf).toSMul
  letI : Module A Bf := (inferInstance : Algebra A Bf).toModule
  letI : IsScalarTower A Af Bf := IsScalarTower.of_algebraMap_eq' rfl
  have hTowerF : algebraMap A Bf = (algebraMap B Bf).comp α := by
    change (σf.comp (algebraMap A Af)) = (algebraMap B Bf).comp α
    exact IsLocalization.map_comp
      (show Submonoid.powers ((f : C) : A) ≤
          Submonoid.comap α (Submonoid.powers (α ((f : C) : A))) from
        Submonoid.powers_le.mpr (Submonoid.mem_powers (α ((f : C) : A))))
  letI : IsScalarTower A B Bf := IsScalarTower.of_algebraMap_eq' hTowerF
  let μf : B →ₗ[A] Bf := (IsScalarTower.toAlgHom A B Bf).toLinearMap
  let g₁f : (Fin d →₀ A) →ₗ[A] (Fin d →₀ Af) :=
    Finsupp.mapRange.linearMap (Algebra.linearMap A Af)
  haveI : IsLocalizedModule (Submonoid.powers ((f : C) : A)) g₁f := by
    dsimp [g₁f]
    infer_instance
  haveI : IsLocalizedModule (Submonoid.powers ((f : C) : A)) μf := by
    dsimp [μf]
    rw [isLocalizedModule_iff_isLocalization]
    simpa [Algebra.algebraMapSubmonoid, hα] using
      (inferInstance : IsLocalization (Submonoid.powers (α ((f : C) : A))) Bf)
  have hMapF : Function.Bijective
      (IsLocalizedModule.map (Submonoid.powers ((f : C) : A)) g₁f μf F) :=
    (IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective g₁f μf).mpr hGlobal
  have hMapEqF : IsLocalizedModule.map (Submonoid.powers ((f : C) : A)) g₁f μf F =
      (Finsupp.linearCombination Af (μf ∘ v₀)).restrictScalars A := by
    dsimp [F, g₁f]
    exact IsLocalizedModule.map_linearCombination
      (Submonoid.powers ((f : C) : A)) Af μf
  have hFinalMap : Function.Bijective (Finsupp.linearCombination Af (μf ∘ v₀)) := by
    change Function.Bijective
      ⇑((Finsupp.linearCombination Af (μf ∘ v₀)).restrictScalars A)
    rw [← hMapEqF]
    exact hMapF
  constructor
  · apply (linearIndependent_iff_injective_finsuppLinearCombination).2
    simpa [Af, Bf, μf, v₀, Function.comp_def] using hFinalMap.1
  · rw [← Finsupp.range_linearCombination]
    exact LinearMap.range_eq_top.mpr
      (by simpa [Af, Bf, μf, v₀, Function.comp_def] using hFinalMap.2)

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
