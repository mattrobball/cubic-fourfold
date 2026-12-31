module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import Mathlib.Analysis.Complex.Basic
public import Hironaka.Scheme.IdealSheaf.Derivative.Sheaf

/-!
# Localization of a prescribed differential frame

The family in this statement is the original finite family of sections on
`V`. Its restrictions give the generators of the localized finite free
module map on an affine neighborhood of `x`. The same restricted sections
give a basis of the actual relative differential sheaf on every affine
subopen of the resulting principal open. The affine section and restriction
comparisons are those of the existing Kähler differential sheaf.
-/

public section

open CategoryTheory AlgebraicGeometry KaehlerDifferential

/-- A finite family whose differentials are a basis at a stalk gives the
corresponding localized finite free module isomorphism on a principal
neighborhood. On every affine subopen of that principal open, the same
original sections give a basis through the canonical relative differential
sheaf derivation. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.local_conditions_survive_shrinking.specified_differential_frame_neighborhood.specified_frame_localization_spread"]
theorem specified_frame_localization_spread
    (X : Scheme) (f : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f]
    (x : X) (V : X.Opens) (hxV : x ∈ V)
    (A : X.affineOpens) (hxA : x ∈ A.1) (hAV : A.1 ≤ V)
    {ι : Type} [Finite ι] (F : ι → Γ(X, V))
    (hF : letI := f.stalkAlgebra x
      ∃ b : Module.Basis ι (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄ℂ],
        ∀ j, b j = D ℂ (X.presheaf.stalk x)
          (X.presheaf.germ V x hxV (F j))) :
    ∃ (s : Γ(X, A.1)),
      s ∉ (A.2.primeIdealOf ⟨x, hxA⟩).asIdeal ∧
      letI := f.hironaka_sectionsAlgebra A.1
        ∃ b : Module.Basis ι (Localization (.powers s))
            (LocalizedModule.Away s Ω[Γ(X, A.1)⁄ℂ]),
          ∀ j, b j = LocalizedModule.mk
            (D ℂ Γ(X, A.1)
              (X.presheaf.map (homOfLE hAV).op (F j))) 1 := by
  classical
  let := f.hironaka_sectionsAlgebra A.1
  let := f.stalkAlgebra x
  let := X.presheaf.algebra_section_stalk ⟨x, hxA⟩
  let := f.isScalarTower_sectionsAlgebra_stalk A.1 hxA
  let R := Γ(X, A.1)
  let M := Ω[R⁄ℂ]
  let p := (A.2.primeIdealOf ⟨x, hxA⟩).asIdeal.primeCompl
  let α : R →ₐ[ℂ] X.presheaf.stalk x := IsScalarTower.toAlgHom ℂ R _
  let d : (ι →₀ R) →ₗ[R] M := Finsupp.linearCombination R (fun j =>
    D ℂ R (X.presheaf.map (homOfLE hAV).op (F j)))
  let g : M →ₗ[R] Ω[X.presheaf.stalk x⁄ℂ] :=
    KaehlerDifferential.map ℂ ℂ R (X.presheaf.stalk x)
  let fM : (ι →₀ R) →ₗ[R] (ι →₀ X.presheaf.stalk x) :=
    Finsupp.mapRange.linearMap (Algebra.linearMap R (X.presheaf.stalk x))
  have hloc : IsLocalization p (X.presheaf.stalk x) := A.2.isLocalization_stalk ⟨x, hxA⟩
  have hscalar : IsScalarTower ℂ R (X.presheaf.stalk x) := inferInstance
  have hg : IsLocalizedModule p g := by
    let : IsLocalization p (X.presheaf.stalk x) := hloc
    exact KaehlerDifferential.isLocalizedModule_map ℂ R (X.presheaf.stalk x) p
  have hfM : IsLocalizedModule p fM := by
    let : IsLocalization p (X.presheaf.stalk x) := hloc
    infer_instance
  have hbasis : ∃ b : Module.Basis ι (X.presheaf.stalk x)
      Ω[X.presheaf.stalk x⁄ℂ], ∀ j, b j = D ℂ (X.presheaf.stalk x)
        (X.presheaf.germ V x hxV (F j)) := by
    simpa using hF
  obtain ⟨b, hb⟩ := hbasis
  let lₓ : (ι →₀ X.presheaf.stalk x) →ₗ[X.presheaf.stalk x]
      Ω[X.presheaf.stalk x⁄ℂ] :=
    IsLocalizedModule.mapExtendScalars p fM g (X.presheaf.stalk x) d
  have hmap_basis (j : ι) : lₓ (Finsupp.single j 1) = b j := by
    dsimp [lₓ]
    have hsingle : fM (Finsupp.single j 1) = Finsupp.single j 1 := by simp [fM]
    rw [← hsingle]
    change (LinearMap.extendScalarsOfIsLocalization p (X.presheaf.stalk x)
      (IsLocalizedModule.map p fM g d)) (fM (Finsupp.single j 1)) = b j
    rw [LinearMap.extendScalarsOfIsLocalization_apply']
    rw [IsLocalizedModule.map_apply]
    simp only [d, Finsupp.linearCombination_single, one_smul]
    change KaehlerDifferential.map ℂ ℂ R (X.presheaf.stalk x)
      (D ℂ R (X.presheaf.map (homOfLE hAV).op (F j))) = b j
    rw [KaehlerDifferential.map_D]
    change D ℂ (X.presheaf.stalk x)
      (algebraMap R (X.presheaf.stalk x)
        ((X.presheaf.map (homOfLE hAV).op) (F j))) = b j
    rw [show algebraMap R (X.presheaf.stalk x) = (X.presheaf.germ A.1 x hxA).hom by rfl]
    have hres := TopCat.Presheaf.germ_res X.presheaf (homOfLE hAV) x hxA
    change D ℂ (X.presheaf.stalk x)
      (((X.presheaf.germ A.1 x hxA).hom ∘
        (X.presheaf.map (homOfLE hAV).op).hom) (F j)) = b j
    have hsection := congrArg (fun q => q.hom (F j)) hres
    change ((X.presheaf.germ A.1 x hxA).hom ∘
      (X.presheaf.map (homOfLE hAV).op).hom) (F j) =
      (X.presheaf.germ V x hxV).hom (F j) at hsection
    rw [hsection]
    exact (hb j).symm
  have hFP : Module.FinitePresentation R M :=
    AlgebraicGeometry.Scheme.IdealSheafData.finitePresentation_kaehlerDifferential_sections f A
  have hlₓ : Function.Bijective lₓ := by
    let b₀ : Module.Basis ι (X.presheaf.stalk x) (ι →₀ X.presheaf.stalk x) :=
      Finsupp.basisSingleOne
    have hrepr : b.repr.toLinearMap.comp lₓ = b₀.repr.toLinearMap := by
      apply b₀.ext
      intro j
      change b.repr (lₓ (Finsupp.single j 1)) = Finsupp.single j 1
      rw [hmap_basis j]
      exact b.repr_self j
    constructor
    · intro z w h
      have hz := congrArg (fun q => q z) hrepr
      have hw := congrArg (fun q => q w) hrepr
      apply b₀.repr.injective
      calc
        b₀.repr z = b.repr (lₓ z) := hz.symm
        _ = b.repr (lₓ w) := congrArg b.repr h
        _ = b₀.repr w := hw
    · intro z
      refine ⟨b₀.repr.symm (b.repr z), ?_⟩
      apply b.repr.injective
      have hh := congrArg (fun q => q (b₀.repr.symm (b.repr z))) hrepr
      simpa [LinearMap.comp_apply] using hh
  have hbij : Function.Bijective (IsLocalizedModule.map p fM g d) := by
    change Function.Bijective lₓ
    exact hlₓ
  obtain ⟨s, hs, hsbij⟩ :=
    Module.FinitePresentation.exists_notMem_bijective d
      (A.2.primeIdealOf ⟨x, hxA⟩).asIdeal fM g hbij
  have hsnot : s ∉ (A.2.primeIdealOf ⟨x, hxA⟩).asIdeal := hs
  have hsbij' : Function.Bijective (LocalizedModule.map (.powers s) d) := hsbij
  let e : LocalizedModule (.powers s) (ι →₀ R) ≃ₗ[Localization (.powers s)]
      LocalizedModule (.powers s) M := LinearEquiv.ofBijective _ hsbij'
  let b₀ : Module.Basis ι R (ι →₀ R) := Finsupp.basisSingleOne
  let fₛ : (ι →₀ R) →ₗ[R] LocalizedModule (.powers s) (ι →₀ R) :=
    LocalizedModule.mkLinearMap (.powers s) (ι →₀ R)
  let : IsLocalizedModule (.powers s) fₛ := inferInstance
  let bₛ := b₀.ofIsLocalizedModule (Localization (.powers s)) (.powers s) fₛ
  let b' := bₛ.map e
  refine ⟨s, hsnot, ?_⟩
  let := f.hironaka_sectionsAlgebra A.1
  refine ⟨b', ?_⟩
  intro j
  change e (bₛ j) = _
  rw [Module.Basis.ofIsLocalizedModule_apply]
  simp [e, fₛ, b₀, d, Finsupp.linearCombination_single, LocalizedModule.map_mk]
  rfl
