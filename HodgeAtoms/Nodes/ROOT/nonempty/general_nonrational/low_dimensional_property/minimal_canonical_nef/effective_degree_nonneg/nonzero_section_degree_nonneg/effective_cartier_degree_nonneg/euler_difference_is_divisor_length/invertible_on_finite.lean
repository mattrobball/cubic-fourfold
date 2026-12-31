module

public meta import HodgeAtoms.Blueprint.Attr

public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Sheaves.LocallySurjective

/-!
An invertible module on a scheme finite over `ℂ` is the structure sheaf.
The finite coordinate algebra is Artinian, so the affine scheme has discrete
underlying space. Local basis sections therefore glue over singleton opens.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.invertible_on_finite"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.invertible_on_finite»
    (Z : Scheme.{0}) (f : Z ⟶ Spec (.of ℂ)) [IsFinite f]
    (M : Z.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z M] :
    let : Algebra ℂ Γ(Z, ⊤) :=
      ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom.toAlgebra
    let : Module ℂ Γ(M, ⊤) := Module.compHom _ (algebraMap ℂ Γ(Z, ⊤))
    Nonempty (M ≅ SheafOfModules.unit Z.ringCatSheaf) ∧
      FiniteDimensional ℂ Γ(M, ⊤) ∧
      Module.finrank ℂ Γ(M, ⊤) = Module.finrank ℂ Γ(Z, ⊤) := by
  classical
  let : Algebra ℂ Γ(Z, ⊤) :=
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop).hom.toAlgebra
  let : Module ℂ Γ(M, ⊤) := Module.compHom _ (algebraMap ℂ Γ(Z, ⊤))
  have hfin : (algebraMap ℂ Γ(Z, ⊤)).Finite :=
    f.finite_appTop.comp (RingHom.Finite.of_surjective
      (Scheme.ΓSpecIso (.of ℂ)).inv.hom
      (Scheme.ΓSpecIso (.of ℂ)).symm.commRingCatIsoToRingEquiv.surjective)
  have : Module.Finite ℂ Γ(Z, ⊤) := RingHom.finite_algebraMap.mp hfin
  have : IsArtinianRing Γ(Z, ⊤) := IsArtinianRing.of_finite ℂ Γ(Z, ⊤)
  have : IsAffine Z := isAffine_of_isAffineHom f
  have : DiscreteTopology (PrimeSpectrum Γ(Z, ⊤)) := inferInstance
  have : DiscreteTopology (Spec Γ(Z, ⊤)) := inferInstanceAs (DiscreteTopology (PrimeSpectrum Γ(Z, ⊤)))
  have : DiscreteTopology Z := (Scheme.homeoOfIso Z.isoSpec).isEmbedding.discreteTopology
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible M
  have hcov : ∀ x : Z, ∃ i : t.I, x ∈ t.X i := by
    intro x
    have htop : ⨆ i, t.X i = ⊤ := by
      simpa [IsOpenCover] using (Opens.coversTop_iff (Z : Type) t.X).mp t.coversTop
    have hx : x ∈ ⨆ i, t.X i := by rw [htop]; exact Opens.mem_top x
    exact Opens.mem_iSup.mp hx
  let ix (x : Z) : t.I := (hcov x).choose
  let W (x : Z) : Z.Opens := ⟨{x}, isOpen_discrete _⟩
  have hW (x : Z) : W x ≤ t.X (ix x) := by
    intro y hy
    have hyx : y = x := Set.mem_singleton_iff.mp hy
    subst y
    exact (hcov x).choose_spec
  let c (x : Z) : Γ(M, W x) ≃ₗ[Γ(Z, W x)] Γ(Z, W x) :=
    Scheme.Modules.trivializationCoordinate M (t.iso (ix x)) (homOfLE (hW x))
  let a (x : Z) : Γ(M, W x) := (c x).symm 1
  let FM : TopCat.Sheaf AddCommGrpCat Z := ⟨M.presheaf, Scheme.Modules.isSheaf M⟩
  have hac : TopCat.Presheaf.IsCompatible M.presheaf W a := by
    intro x y
    by_cases hxy : x = y
    · subst y
      congr 1
    · apply TopCat.Presheaf.section_ext FM
      intro z hz
      have hzx : z = x := Set.mem_singleton_iff.mp hz.1
      have hzy : z = y := Set.mem_singleton_iff.mp hz.2
      exact (hxy (hzx.symm.trans hzy)).elim
  have hcover : (⊤ : Z.Opens) ≤ ⨆ x, W x := by
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, Set.mem_singleton x⟩
  obtain ⟨s₀, hs₀, -⟩ := FM.existsUnique_gluing' W ⊤
    (fun _ ↦ homOfLE le_top) hcover a hac
  let s : M.sections := M.val.sectionsMk
    (fun U ↦ M.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s₀)
    (by
      intro U V g
      change M.presheaf.map g (M.presheaf.map _ s₀) = M.presheaf.map _ s₀
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      congr 2)
  let φ : SheafOfModules.unit Z.ringCatSheaf ⟶ M := M.unitHomEquiv.symm s
  have happ (U : Z.Opens) (r : Γ(Z, U)) :
      Scheme.Modules.Hom.app φ U r = r • M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op s₀ := by
    rfl
  have hlocal (x : Z) (r : Γ(Z, W x)) : c x (Scheme.Modules.Hom.app φ (W x) r) = r := by
    rw [happ, hs₀ x, LinearEquiv.map_smul]
    simp [a, smul_eq_mul]
  have hbij (x : Z) : Function.Bijective (Scheme.Modules.Hom.app φ (W x)) := by
    have heq : (Scheme.Modules.Hom.app φ (W x) : Γ(Z, W x) → Γ(M, W x)) = (c x).symm := by
      funext r
      apply (c x).injective
      rw [hlocal, LinearEquiv.apply_symm_apply]
    rw [heq]
    exact (c x).symm.bijective
  have hinj (U : Z.Opens) : Function.Injective (Scheme.Modules.Hom.app φ U) := by
    intro r q hrq
    apply TopCat.Presheaf.IsSheaf.section_ext Z.sheaf.property
    intro x hx
    have hWU : W x ≤ U := by
      intro y hy
      have hyx : y = x := Set.mem_singleton_iff.mp hy
      simpa [hyx] using hx
    refine ⟨W x, hWU, Set.mem_singleton x, ?_⟩
    apply (hbij x).1
    have hnat := (Scheme.Modules.Hom.mapPresheaf φ).naturality_apply (homOfLE hWU).op r
    have hnat' := (Scheme.Modules.Hom.mapPresheaf φ).naturality_apply (homOfLE hWU).op q
    exact hnat.trans ((congrArg (M.presheaf.map (homOfLE hWU).op) hrq).trans hnat'.symm)
  have hsurj : TopCat.Presheaf.IsLocallySurjective (Scheme.Modules.Hom.mapPresheaf φ) := by
    apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
    intro U b x hx
    have hWU : W x ≤ U := by
      intro y hy
      have hyx : y = x := Set.mem_singleton_iff.mp hy
      simpa [hyx] using hx
    obtain ⟨r, hr⟩ := (hbij x).2 (M.presheaf.map (homOfLE hWU).op b)
    exact ⟨W x, hWU, ⟨r, hr⟩, Set.mem_singleton x⟩
  let ψ := (SheafOfModules.toSheaf Z.ringCatSheaf).map φ
  have : CategoryTheory.Sheaf.IsLocallyInjective ψ :=
    (CategoryTheory.Sheaf.isLocallyInjective_iff_injective ψ).mpr (fun U ↦ hinj U.unop)
  have : CategoryTheory.Sheaf.IsLocallySurjective ψ := hsurj
  have : IsIso ψ := (CategoryTheory.Sheaf.isLocallyBijective_iff_isIso ψ).mp ⟨inferInstance, inferInstance⟩
  have : IsIso (Scheme.Modules.Hom.mapPresheaf φ) :=
    (sheafToPresheaf _ _).map_isIso ψ
  have : IsIso ((Scheme.Modules.toPresheaf Z).map φ) := by
    change IsIso (Scheme.Modules.Hom.mapPresheaf φ)
    infer_instance
  have : IsIso φ := isIso_of_reflects_iso (C := Z.Modules) φ (Scheme.Modules.toPresheaf Z)
  have e : SheafOfModules.unit Z.ringCatSheaf ≅ M := asIso φ
  refine ⟨⟨e.symm⟩, ?_⟩
  let E : Γ(Z, ⊤) ≃ₗ[Γ(Z, ⊤)] Γ(M, ⊤) :=
    ((SheafOfModules.evaluation Z.ringCatSheaf (op ⊤)).mapIso e).toLinearEquiv
  have : IsScalarTower ℂ Γ(Z, ⊤) Γ(M, ⊤) :=
    IsScalarTower.restrictScalars ℂ Γ(Z, ⊤) Γ(M, ⊤)
  let EC : Γ(Z, ⊤) ≃ₗ[ℂ] Γ(M, ⊤) := E.restrictScalars ℂ
  exact ⟨Module.Finite.equiv EC, EC.symm.finrank_eq⟩
