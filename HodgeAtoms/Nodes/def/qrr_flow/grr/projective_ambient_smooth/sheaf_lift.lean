module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import StacksFrontier.AlgebraicGeometry.Smooth.InfinitesimalLifting
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.picard_class_surjective.square_zero_dim_one_picard_lifting

/-! # Lifting a line bundle over a small extension -/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A line bundle on a prestable curve over an Artinian local ring lifts to every flat lift of the
curve along a small extension. -/
theorem exists_invertibleSheaf_lift_of_smallExtension
    {B' B : CommRingCat.{0}} (φ : B' ⟶ B) (hφ : Stacks.InfinitesimalLifting.IsSmallExtension φ)
    {X X' : Scheme.{0}} {f : X ⟶ Spec B} {f' : X' ⟶ Spec B'} {p : X ⟶ X'} [PrestableFamily f']
    (hsq : IsPullback p f f' (Spec.map φ)) (L : InvertibleSheaf X) :
    ∃ L' : InvertibleSheaf X', Nonempty ((Scheme.Modules.pullback p).obj L'.obj ≅ L.obj) := by
  -- Unpack the small extension: both rings local Artinian, `φ` surjective, kernel of length 1.
  obtain ⟨hB'loc, hBloc, hB'art, hBart, hsurj, hlen⟩ := hφ
  haveI : IsLocalRing B' := hB'loc
  haveI : IsLocalRing B := hBloc
  haveI : IsArtinianRing B' := hB'art
  haveI : IsArtinianRing B := hBart
  -- (a) `p` is a closed immersion: base change of `Spec.map φ`.
  haveI : IsClosedImmersion (Spec.map φ) := IsClosedImmersion.spec_of_surjective φ hsurj
  haveI : IsClosedImmersion p :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hsq.flip inferInstance
  -- The pullback family `f` is again prestable.
  haveI : PrestableFamily f := PrestableFamily.of_isPullback hsq
  -- (b) `X` and `X'` are Noetherian: finite presentation over Artinian (hence Noetherian) bases.
  haveI : IsNoetherianRing B' := inferInstance
  haveI : IsNoetherianRing B := inferInstance
  haveI : IsNoetherian (Spec B') := inferInstance
  haveI : IsNoetherian (Spec B) := inferInstance
  haveI : IsLocallyNoetherian X' := LocallyOfFiniteType.isLocallyNoetherian f'
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  haveI : CompactSpace X' := ⟨by
    have h := QuasiCompact.isCompact_preimage (f := f') Set.univ isOpen_univ isCompact_univ
    simpa using h⟩
  haveI : CompactSpace X := ⟨by
    have h := QuasiCompact.isCompact_preimage (f := f) Set.univ isOpen_univ isCompact_univ
    simpa using h⟩
  haveI : IsNoetherian X' := ⟨⟩
  haveI : IsNoetherian X := ⟨⟩
  -- (c) `topologicalKrullDim X' ≤ 1`: relative dimension at most one over a one-point base.
  haveI : Subsingleton ↥(Spec B') := ⟨fun a b ↦ by
    have key : ∀ c : ↥(Spec B'), c.asIdeal = IsLocalRing.maximalIdeal B' := fun c ↦ by
      have hc : c.asIdeal.IsPrime := c.isPrime
      exact IsLocalRing.eq_maximalIdeal (IsArtinianRing.isMaximal_of_isPrime c.asIdeal)
    exact PrimeSpectrum.ext ((key a).trans (key b).symm)⟩
  haveI : Nonempty ↥(Spec B') :=
    ⟨⟨IsLocalRing.maximalIdeal B', inferInstance⟩⟩
  haveI : IrreducibleSpace ↥(Spec B') :=
    { toNonempty := inferInstance, toPreirreducibleSpace := inferInstance }
  have hdimSpec : topologicalKrullDim ↥(Spec B') = 0 :=
    TauCeti.topologicalKrullDim_eq_zero_iff_subsingleton.mpr inferInstance
  have hdim : topologicalKrullDim X' ≤ 1 := by
    have hle := topologicalKrullDim_le_add_of_relativeDimensionLE (d := 1) f'
    rw [hdimSpec] at hle
    exact hle.trans (by simp)
  -- (d) Square-zero kernel, first at ring level: `(ker φ)^2 = 0`.
  have hker_sq : (RingHom.ker φ.hom) ^ 2 = ⊥ := by
    haveI : IsSimpleModule B' (RingHom.ker φ.hom) := Module.length_eq_one_iff.mp hlen
    haveI : Nontrivial (RingHom.ker φ.hom) :=
      IsSimpleModule.nontrivial B' (RingHom.ker φ.hom)
    have hle : (RingHom.ker φ.hom) ^ 2 ≤ RingHom.ker φ.hom :=
      Ideal.pow_le_self (by norm_num)
    rcases IsSimpleOrder.eq_bot_or_eq_top
        (Submodule.comap (RingHom.ker φ.hom).subtype ((RingHom.ker φ.hom) ^ 2)) with
      hbot | htop
    · -- `(ker φ)^2` is the zero submodule of `ker φ`, hence zero.
      apply le_antisymm _ bot_le
      intro x hx
      have hx0 : (⟨x, hle hx⟩ : RingHom.ker φ.hom) ∈
          Submodule.comap (RingHom.ker φ.hom).subtype ((RingHom.ker φ.hom) ^ 2) := hx
      rw [hbot] at hx0
      have : x = 0 := by
        have h0 := (Submodule.mem_bot (R := B')).mp hx0
        exact congrArg Subtype.val h0
      rw [this]
      exact Submodule.zero_mem _
    · -- Otherwise `(ker φ)^2 = ker φ`, contradicting Nakayama since `ker φ ≤ maximalIdeal`.
      have hI2 : (RingHom.ker φ.hom) ^ 2 = RingHom.ker φ.hom := by
        apply le_antisymm hle
        intro x hx
        have hxmem : (⟨x, hx⟩ : RingHom.ker φ.hom) ∈
            Submodule.comap (RingHom.ker φ.hom).subtype ((RingHom.ker φ.hom) ^ 2) := by
          rw [htop]
          exact Submodule.mem_top
        exact hxmem
      have hI_ne_bot : RingHom.ker φ.hom ≠ ⊥ := by
        obtain ⟨x, hx⟩ : ∃ x : RingHom.ker φ.hom, x ≠ 0 := exists_ne 0
        intro hbotI
        apply hx
        apply Subtype.ext
        have hxmem : (x : B') ∈ (⊥ : Ideal B') := hbotI ▸ x.property
        simpa using hxmem
      have hI_ne_top : RingHom.ker φ.hom ≠ ⊤ := by
        intro htopI
        have h1 : (1 : B') ∈ RingHom.ker φ.hom := htopI.symm ▸ Submodule.mem_top
        have h10 : (1 : B) = 0 := by
          have := RingHom.mem_ker.mp h1
          simpa using this
        exact one_ne_zero h10
      have hle_max : RingHom.ker φ.hom ≤ IsLocalRing.maximalIdeal B' :=
        IsLocalRing.le_maximalIdeal hI_ne_top
      have hIN : RingHom.ker φ.hom ≤
          IsLocalRing.maximalIdeal B' • RingHom.ker φ.hom := by
        rw [Ideal.smul_eq_mul]
        calc RingHom.ker φ.hom = (RingHom.ker φ.hom) ^ 2 := hI2.symm
          _ = RingHom.ker φ.hom * RingHom.ker φ.hom := pow_two _
          _ ≤ IsLocalRing.maximalIdeal B' * RingHom.ker φ.hom :=
              Ideal.mul_mono hle_max le_rfl
      exact absurd (Submodule.eq_bot_of_le_smul_of_le_jacobson
        (IsLocalRing.maximalIdeal B') (RingHom.ker φ.hom)
        (Ideal.fg_of_isNoetherianRing _) hIN
        (IsLocalRing.ringJacobson_eq_maximalIdeal (R := B')).ge) hI_ne_bot
  -- Square-zero kernel at scheme level, transported along the pullback square.
  have hspec_sq : (Spec.map φ).ker ^ 2 = 0 := by
    have hJ2 : ((RingHom.ker φ.hom).map (Scheme.ΓSpecIso B').inv.hom) ^ 2 = ⊥ := by
      rw [← Ideal.map_pow, hker_sq, Ideal.map_bot]
    rw [Scheme.Hom.ker_Spec_map, ← Scheme.IdealSheafData.ofIdealTop_pow, hJ2]
    exact (Scheme.IdealSheafData.ofIdealTop_eq_bot_iff
      (⊥ : Ideal Γ(Spec B', ⊤))).mpr rfl
  have hp_sq : p.ker ^ 2 = 0 := by
    rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback (Spec.map φ) hsq,
      ← Scheme.IdealSheafData.comap_pow, hspec_sq]
    exact Scheme.IdealSheafData.comap_bot f'
  -- Apply square-zero Picard lifting along `p` and pack the result as an invertible sheaf.
  have hLinv : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  obtain ⟨L'obj, hL'inv, ⟨iso⟩⟩ :=
    square_zero_dim_one_picard_lifting p inferInstance hdim hp_sq L.obj hLinv
  exact ⟨⟨L'obj, hL'inv⟩, ⟨iso⟩⟩

end HodgeAtoms.Stack
