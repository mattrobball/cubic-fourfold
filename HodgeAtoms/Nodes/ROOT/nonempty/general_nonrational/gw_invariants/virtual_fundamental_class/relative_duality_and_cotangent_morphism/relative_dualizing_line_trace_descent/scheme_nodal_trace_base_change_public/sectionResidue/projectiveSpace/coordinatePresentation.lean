module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.frames
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_differential_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.unitOfIdentity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.chartMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.baseChangeIsoOpenImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.extVanishingChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derivedHomExtOfAffineCover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derivedHomGlueClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.exists.restrict.helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.coordinatePresentation.wedgeMod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.coordinatePresentation.standardChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.projectiveSpace.coordinatePresentation.chartCompare
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange
import StacksFrontier.AlgebraicGeometry.Flatness.QuotientBaseChange
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.RegularOpenIndependence

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule ι_mem_homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso derivedPullbackStructureSheafIso)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "ω[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
set_option quotPrecheck false in
/-- The quotient map of `A` by the ideal of the sequence `r`. -/
local notation "quot[" A ", " r "]" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
  (Ideal.span (Set.range (dotProductEquiv A (Fin _) r)))))
set_option quotPrecheck false in
/-- The closed subscheme of `Spec A` cut out by the sequence `r`. -/
local notation "V[" A ", " r "]" => Spec (CommRingCat.of
  (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin _) r))))

attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor
local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))

/-- Suppose a section lies in the j-th coordinate open of projective n-space and a derived map satisfies the degree-zero Koszul formula on a single affine presentation of the entire section by weakly regular equations in the differential wedge frame. After subtracting multiples of coordinate j from the other coordinates, the same map satisfies this formula on the full j-th coordinate open with the new ordered ratios as weakly regular equations, the quotient isomorphic to the base and the corresponding differential wedge frame. -/
theorem projectiveResidue_coordinatePresentation {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (σ : Spec (CommRingCat.of R) ⟶ Proj (homogeneousSubmodule R M))
    (hσ : σ ≫ projToSpec R M = 𝟙 _)
    (ρ : R[σ].obj (derivedStructureSheaf _) ⟶ (D[Proj (homogeneousSubmodule R M), -(n : ℤ)]).obj
      (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))))
    (j : ULift.{u} (Fin (n + 1)))
    (hj : ∀ z, σ z ∈ Proj.basicOpen (homogeneousSubmodule R M) (SymmetricAlgebra.ι R M (b j)))
    (A : CommRingCat.{u}) (g : Fin n → A)
      (a : Spec A ⟶ Proj (homogeneousSubmodule R M)) [IsOpenImmersion a]
      (k : V[A, g] ⟶ Spec (CommRingCat.of R)) (sq : IsPullback k quot[A, g] σ a)
      (t : (pullback a).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) ≅
        tilde (ModuleCat.of A A))
    (hk : IsIso k)
    (hg : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn g))
    (ht : IsFrameOfSection a t ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app
        (op (a ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) a g)))
    (hρ : IsKoszulTraceDegreeZero σ _ _ (by omega) ρ g a k sq (structureSheafFrame k) t) :
    ∃ (d : ULift.{u} (Fin (n + 1)) → R)
    (b' : Module.Basis (ULift.{u} (Fin (n + 1))) R M)
    (A₁ : CommRingCat.{u}) (g₁ : Fin n → A₁)
      (a₁ : Spec A₁ ⟶ Proj (homogeneousSubmodule R M)) (_ : IsOpenImmersion a₁)
      (k₁ : V[A₁, g₁] ⟶ Spec (CommRingCat.of R)) (sq₁ : IsPullback k₁ quot[A₁, g₁] σ a₁)
      (t₁ : (pullback a₁).obj (Proj.twistingSheaf (homogeneousSubmodule R M) (-(n + 1 : ℤ))) ≅
        tilde (ModuleCat.of A₁ A₁)),
      d j = 0 ∧ (∀ i, b' i = b i - d i • b j) ∧
      IsIso k₁ ∧ RingTheory.Sequence.IsWeaklyRegular A₁ (List.ofFn g₁) ∧
      IsFrameOfSection a₁ t₁ ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose.hom.val.app
        (op (a₁ ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) a₁ g₁)) ∧
      IsKoszulTraceDegreeZero σ _ _ (by omega) ρ g₁ a₁ k₁ sq₁ (structureSheafFrame k₁) t₁ ∧
      let H := homogeneousSubmodule R M
      let x (i : Fin (n + 1)) := SymmetricAlgebra.ι R M (b' (ULift.up i))
      let hx (i : Fin (n + 1)) : x i ∈ H 1 := ι_mem_homogeneousSubmodule R M _
      let y (i : Fin n) := (Proj.awayToSection H (x j.down))
        (HomogeneousLocalization.Away.mk H (hx j.down) 1 (x (j.down.succAbove i)) (by simpa using hx _))
      a₁ ''ᵁ ⊤ = Proj.basicOpen H (x j.down) ∧ ∀ i, HEq (affineChartSection a₁ (g₁ i)) (y i) := by
  classical
  obtain ⟨d, b', A₁, g₁, a₁, ha₁, k₁, sq₁, t₁, hd, hb', hk₁, hg₁, ht₁, ha₁_range, hsec_heq⟩ :=
    projectiveResidue_standardChart n b σ hσ j hj
  refine ⟨d, b', A₁, g₁, a₁, ha₁, k₁, sq₁, t₁, hd, hb', hk₁, hg₁, ht₁, ?_, ha₁_range, hsec_heq⟩
  let H := homogeneousSubmodule R M
  let P := Proj H
  let T := Proj.twistingSheaf H (-(n + 1 : ℤ))
  let U0 := SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf
  let τGlob : R[σ].obj ((D[Spec (CommRingCat.of R), -1]).obj U0) ⟶
      (D[P, -1 - (n : ℤ)]).obj T :=
    shiftedPushforwardMap σ (show 1 + (-1 : ℤ) = 0 by omega) (by omega) ρ
  have hρ_trace : IsSchemeAffineKoszulTrace σ U0 T τGlob g a k sq (structureSheafFrame k) t :=
    (isKoszulTraceDegreeZero_iff σ U0 T (by omega) ρ g a k sq (structureSheafFrame k) t).mp hρ
  refine (isKoszulTraceDegreeZero_iff σ U0 T (by omega) ρ g₁ a₁ k₁ sq₁
    (structureSheafFrame k₁) t₁).mpr
      ((isSchemeAffineKoszulTrace_iff_map σ U0 T g₁ a₁ k₁ sq₁
        (structureSheafFrame k₁) t₁ τGlob).mpr ?_)
  obtain ⟨τ₁, hτ₁, -⟩ := IsSchemeAffineKoszulMap.existsUnique σ U0 T g₁ a₁ k₁ sq₁
    (structureSheafFrame k₁) t₁ hg₁
    (isSchemeAffineBaseChangeMap_isIso_of_isOpenImmersion σ U0 g₁ a₁ k₁ sq₁
      (structureSheafFrame k₁))
  -- It suffices to prove `L[a₁].map τGlob = τ₁` on `Spec A₁`.
  suffices hEq : L[a₁].map τGlob = τ₁ by
    rw [hEq]
    exact hτ₁
  -- Helper: pull back an affine Koszul pullback square along an affine open immersion `Spec φ`.
  have restrictSq : ∀ {C₁ C₂ : CommRingCat.{u}} (φ : C₁ →+* C₂)
      [IsOpenImmersion (Spec.map (CommRingCat.ofHom φ))]
      (r : Fin n → C₁) (c : Spec C₁ ⟶ P)
      (k' : V[C₁, r] ⟶ Spec (CommRingCat.of R)) (sq' : IsPullback k' quot[C₁, r] σ c),
      let I : Ideal C₁ := Ideal.span (Set.range (dotProductEquiv C₁ (Fin n) r))
      let I' : Ideal C₂ := Ideal.span (Set.range (dotProductEquiv C₂ (Fin n) (φ ∘ r)))
      ∃ hI : I ≤ I'.comap φ,
        IsPullback (Spec.map (CommRingCat.ofHom (Ideal.quotientMap I' φ hI)) ≫ k')
          quot[C₂, φ ∘ r] σ (Spec.map (CommRingCat.ofHom φ) ≫ c) := by
    intro C₁ C₂ φ _ r c k' sq'
    dsimp only
    let I : Ideal C₁ := Ideal.span (Set.range (dotProductEquiv C₁ (Fin n) r))
    let I' : Ideal C₂ := Ideal.span (Set.range (dotProductEquiv C₂ (Fin n) (φ ∘ r)))
    have hsI : I' = I.map φ := by
      dsimp only [I, I']
      rw [koszulSequenceIdeal_eq_functionalRange, koszulSequenceIdeal_eq_functionalRange]
      simp only [Ideal.map_ofList, List.map_ofFn]
    have hI : I ≤ I'.comap φ := hsI ▸ Ideal.le_comap_map
    have sq0_aux : ∀ (J : Ideal C₂) (hJ : I ≤ J.comap φ), J = I.map φ →
        IsPullback (Spec.map (CommRingCat.ofHom (Ideal.quotientMap J φ hJ)))
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) (Spec.map (CommRingCat.ofHom φ)) := by
      rintro J hJ rfl
      exact (Stacks.Flatness.isPullback_SpecMap_quotient (CommRingCat.ofHom φ) I).flip
    exact ⟨hI, (sq0_aux I' hI hsI).paste_horiz sq'⟩
  -- Use `derivedHom_ext_of_affine_cover` on `Spec A₁` with charts either disjoint from `σ` or
  -- lying inside `a`.
  let K := L[a₁].obj (R[σ].obj ((D[Spec (CommRingCat.of R), -1]).obj U0))
  let L := L[a₁].obj ((D[P, -1 - (n : ℤ)]).obj T)
  let G : ∀ {B : CommRingCat.{u}}, (Spec B ⟶ Spec A₁) → Prop :=
    fun {B} u => IsOpenImmersion u ∧
      ((∀ z : Spec (CommRingCat.of R), σ z ∉ Set.range (u ≫ a₁)) ∨
        Set.range (u ≫ a₁) ⊆ Set.range a)
  refine derivedHom_ext_of_affine_cover (P := Spec A₁) (K := K) (L := L) G
    (fun _ h => h.1) ?_ ?_ ?_ (L[a₁].map τGlob) τ₁ ?_
  · -- Covering of `Spec A₁` by charts in `G`.
    intro x
    by_cases hx : x ∈ Set.range quot[A₁, g₁]
    · obtain ⟨w, rfl⟩ := hx
      have hxa : a₁ (quot[A₁, g₁] w) ∈ Set.range a := by
        have h1 : a₁ (quot[A₁, g₁] w) = σ (k₁ w) := by
          have := congrArg (fun f : V[A₁, g₁] ⟶ P => f w) sq₁.w
          simpa [Scheme.Hom.comp_apply] using this.symm
        have h2 : σ (k₁ w) = a (quot[A, g] (inv k (k₁ w))) := by
          have hk_inv : k (inv k (k₁ w)) = k₁ w := by
            rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
            rfl
          have hsq := congrArg (fun f : V[A, g] ⟶ P => f (inv k (k₁ w))) sq.w
          simpa [Scheme.Hom.comp_apply, hk_inv] using hsq
        exact ⟨quot[A, g] (inv k (k₁ w)), (h1.trans h2).symm⟩
      have hopen : IsOpen ((a₁ ⁻¹ᵁ a.opensRange : (Spec A₁).Opens) : Set (Spec A₁)) :=
        (a₁ ⁻¹ᵁ a.opensRange).isOpen
      have hmem : quot[A₁, g₁] w ∈ ((a₁ ⁻¹ᵁ a.opensRange : (Spec A₁).Opens) : Set (Spec A₁)) := hxa
      obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVsub⟩ :=
        (Spec A₁).isBasis_affineOpens.exists_subset_of_mem_open hmem hopen
      replace hV : IsAffineOpen V := hV
      have hr : Set.range hV.fromSpec = (V : Set (Spec A₁)) := hV.range_fromSpec
      obtain ⟨z, hz⟩ : quot[A₁, g₁] w ∈ Set.range hV.fromSpec := hr ▸ hxV
      refine ⟨_, hV.fromSpec, z, ⟨inferInstance, Or.inr ?_⟩, hz⟩
      rintro y ⟨t', rfl⟩
      have ht' : hV.fromSpec t' ∈ (V : Set (Spec A₁)) := hr ▸ ⟨t', rfl⟩
      exact hVsub ht'
    · have hclosed : IsClosed (Set.range quot[A₁, g₁]) :=
        (inferInstance : IsClosedImmersion quot[A₁, g₁]).isClosedEmbedding.isClosed_range
      obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVsub⟩ :=
        (Spec A₁).isBasis_affineOpens.exists_subset_of_mem_open
          (show x ∈ (Set.range quot[A₁, g₁])ᶜ from hx) hclosed.isOpen_compl
      replace hV : IsAffineOpen V := hV
      have hr : Set.range hV.fromSpec = (V : Set (Spec A₁)) := hV.range_fromSpec
      obtain ⟨z, hz⟩ : x ∈ Set.range hV.fromSpec := hr ▸ hxV
      refine ⟨_, hV.fromSpec, z, ⟨inferInstance, Or.inl ?_⟩, hz⟩
      intro y hy
      obtain ⟨t', ht'⟩ := hy
      have hσy : σ y = a₁ (quot[A₁, g₁] (inv k₁ y)) := by
        have hk_inv : k₁ (inv k₁ y) = y := by
          rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
          rfl
        have hsq := congrArg (fun f : V[A₁, g₁] ⟶ P => f (inv k₁ y)) sq₁.w
        simpa [Scheme.Hom.comp_apply, hk_inv] using hsq
      have ha₁_eq : a₁ (hV.fromSpec t') = a₁ (quot[A₁, g₁] (inv k₁ y)) := by
        simpa [Scheme.Hom.comp_apply] using ht'.trans hσy
      have hpt : hV.fromSpec t' = quot[A₁, g₁] (inv k₁ y) :=
        a₁.isOpenEmbedding.injective ha₁_eq
      exact hVsub (hr ▸ ⟨t', rfl⟩) ⟨inv k₁ y, hpt.symm⟩
  · -- Stability under passing to smaller affine opens.
    intro B B' u w hw hu
    have := hu.1
    refine ⟨inferInstance, hu.2.imp (fun hdisj z hz => ?_) (fun hsub y hy => ?_)⟩
    · obtain ⟨t', ht'⟩ := hz
      exact hdisj z ⟨w t', by simpa [Scheme.Hom.comp_apply] using ht'⟩
    · obtain ⟨t', ht'⟩ := hy
      exact hsub ⟨w t', by simpa [Scheme.Hom.comp_apply] using ht'⟩
  · -- Negative Ext vanishing on every affine open in `G`.
    intro B u hu m hm
    have := hu.1
    obtain ⟨φ₁, rfl⟩ : ∃ φ₁ : A₁ →+* B, Spec.map (CommRingCat.ofHom φ₁) = u :=
      ⟨(Spec.preimage u).hom, Spec.map_preimage u⟩
    let u' : Spec B ⟶ Spec A₁ := Spec.map (CommRingCat.ofHom φ₁)
    obtain ⟨hI₁, sq₁'⟩ := restrictSq φ₁ g₁ a₁ k₁ sq₁
    have hflat₁ : φ₁.Flat := Flat.SpecMap_iff.mp (inferInstance : Flat u')
    have hregB : RingTheory.Sequence.IsWeaklyRegular B (List.ofFn (φ₁ ∘ g₁)) :=
      Stacks.AlgebraicGeometry.isWeaklyRegular_ofFn_map_of_flat φ₁ hflat₁ g₁ hg₁
    have hk₁'_open : IsOpenImmersion
        (Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ φ₁ hI₁)) ≫ k₁) := by
      have h1 : IsOpenImmersion (Limits.pullback.fst σ (u' ≫ a₁)) := inferInstance
      have h2 : IsOpenImmersion sq₁'.isoPullback.hom := IsOpenImmersion.of_isIso _
      rw [← sq₁'.isoPullback_hom_fst]
      exact IsOpenImmersion.comp _ _
    have : Flat (Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ φ₁ hI₁)) ≫ k₁) := inferInstance
    have hsub := subsingleton_shiftedHom_of_chart σ U0 T (φ₁ ∘ g₁) (u' ≫ a₁)
      (Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ φ₁ hI₁)) ≫ k₁) sq₁'
      (structureSheafFrame _) (targetFrameRestrict u' a₁ t₁) hregB m hm
    exact Stacks.DerivedGlueing.subsingleton_shiftedHom_of_iso
      ((Scheme.Modules.derivedPullbackComp u' a₁).app _)
      ((Scheme.Modules.derivedPullbackComp u' a₁).app _) m hsub
  · -- Agreement of `L[a₁].map τGlob` and `τ₁` on every chart `u` in `G`.
    intro B u hu
    have := hu.1
    rcases hu.2 with hdisj | hsub
    · -- Disjoint from `σ`: the source vanishes.
      have hzero : Limits.IsZero (L[u ≫ a₁].obj (R[σ].obj ((D[Spec (CommRingCat.of R), -1]).obj U0))) :=
        isZero_derivedPullback_derivedPushforward_of_disjoint σ (u ≫ a₁) hdisj _
      have hzero' : Limits.IsZero (L[u].obj K) :=
        hzero.of_iso ((Scheme.Modules.derivedPullbackComp u a₁).app _)
      exact hzero'.eq_of_src _ _
    · -- Contained in `a`: restrict both presentations to `Spec B` and apply `chartCompare`.
      let v : Spec B ⟶ Spec A := IsOpenImmersion.lift a (u ≫ a₁) hsub
      have hv_fac : v ≫ a = u ≫ a₁ := IsOpenImmersion.lift_fac a (u ≫ a₁) hsub
      have : IsOpenImmersion v := by
        have : IsOpenImmersion (v ≫ a) := hv_fac.symm ▸ inferInstance
        exact IsOpenImmersion.of_comp v a
      obtain ⟨φ₁, rfl⟩ : ∃ φ₁ : A₁ →+* B, Spec.map (CommRingCat.ofHom φ₁) = u :=
        ⟨(Spec.preimage u).hom, Spec.map_preimage u⟩
      obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : A →+* B, Spec.map (CommRingCat.ofHom φ₀) = v :=
        ⟨(Spec.preimage v).hom, Spec.map_preimage v⟩
      let u' : Spec B ⟶ Spec A₁ := Spec.map (CommRingCat.ofHom φ₁)
      let v' : Spec B ⟶ Spec A := Spec.map (CommRingCat.ofHom φ₀)
      have : IsOpenImmersion v' := by dsimp only [v']; rw [hφ₀]; infer_instance
      have hv'_fac : v' ≫ a = u' ≫ a₁ := by dsimp only [v', u']; rw [hφ₀, hv_fac]
      -- Restrict `hτ₁` along `u'`.
      obtain ⟨hI₁, sq₁'⟩ := restrictSq φ₁ g₁ a₁ k₁ sq₁
      let τ₁B : L[u' ≫ a₁].obj (R[σ].obj ((D[Spec (CommRingCat.of R), -1]).obj U0)) ⟶
          L[u' ≫ a₁].obj ((D[P, -1 - (n : ℤ)]).obj T) :=
        (Scheme.Modules.derivedPullbackComp u' a₁).inv.app _ ≫ L[u'].map τ₁ ≫
          (Scheme.Modules.derivedPullbackComp u' a₁).hom.app _
      have hτ₁_comm : L[u'].map τ₁ ≫ (Scheme.Modules.derivedPullbackComp u' a₁).hom.app _ =
          (Scheme.Modules.derivedPullbackComp u' a₁).hom.app _ ≫ τ₁B := by
        dsimp only [τ₁B]
        rw [Iso.hom_inv_id_app_assoc]
      have hτ₁B := IsSchemeAffineKoszulMap.restrict σ U0 T φ₁ g₁ hI₁ a₁ k₁ sq₁
        (structureSheafFrame k₁) t₁ sq₁' hg₁ τ₁ τ₁B hτ₁_comm hτ₁
      rw [lineFrameRestrict_structureSheafFrame] at hτ₁B
      -- Restrict `hρ_trace` along `v'`.
      obtain ⟨hI₀, sq₀'⟩ := restrictSq φ₀ g a k sq
      have hρB_v' := IsSchemeAffineKoszulTrace.restrict σ U0 T τGlob φ₀ g hI₀ a k sq sq₀'
        (structureSheafFrame k) t hg hρ_trace
      rw [lineFrameRestrict_structureSheafFrame] at hρB_v'
      have hρB_v := (isSchemeAffineKoszulTrace_iff_map σ U0 T (φ₀ ∘ g) (v' ≫ a) _ sq₀'
        (structureSheafFrame _) (targetFrameRestrict v' a t) τGlob).mp hρB_v'
      -- Restrict the two frame conditions `ht` and `ht₁`.
      have hU₁ : (u' ≫ a₁) ''ᵁ ⊤ ≤ a₁ ''ᵁ ⊤ := by
        rintro z ⟨y, -, rfl⟩
        exact ⟨u' y, trivial, rfl⟩
      have ht₁B : IsFrameOfSection (u' ≫ a₁) (targetFrameRestrict u' a₁ t₁)
          ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose.hom.val.app
            (op ((u' ≫ a₁) ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) (u' ≫ a₁) (φ₁ ∘ g₁))) := by
        have hw₁ : T.presheaf.map (homOfLE hU₁).op
            ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose.hom.val.app
              (op (a₁ ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) a₁ g₁)) =
            (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose.hom.val.app
              (op ((u' ≫ a₁) ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) (u' ≫ a₁) (φ₁ ∘ g₁)) :=
          (PresheafOfModules.naturality_apply
            (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose.hom.val
            (homOfLE hU₁).op (affineChartWedge (projToSpec R M) a₁ g₁)).symm.trans
              (congrArg ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose.hom.val.app
                (op ((u' ≫ a₁) ''ᵁ ⊤))) (affineChartWedge_restrict (projToSpec R M) φ₁ a₁ g₁ hU₁))
        exact isFrameOfSection_restrict a₁ u' t₁ _ hU₁ _ hw₁ ht₁
      have hU₀ : (v' ≫ a) ''ᵁ ⊤ ≤ a ''ᵁ ⊤ := by
        rintro z ⟨y, -, rfl⟩
        exact ⟨v' y, trivial, rfl⟩
      have ht₀B_v : IsFrameOfSection (v' ≫ a) (targetFrameRestrict v' a t)
          ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app
            (op ((v' ≫ a) ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) (v' ≫ a) (φ₀ ∘ g))) := by
        have hw₀ : T.presheaf.map (homOfLE hU₀).op
            ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app
              (op (a ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) a g)) =
            (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app
              (op ((v' ≫ a) ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) (v' ≫ a) (φ₀ ∘ g)) :=
          (PresheafOfModules.naturality_apply
            (ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val
            (homOfLE hU₀).op (affineChartWedge (projToSpec R M) a g)).symm.trans
              (congrArg ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app
                (op ((v' ≫ a) ''ᵁ ⊤))) (affineChartWedge_restrict (projToSpec R M) φ₀ a g hU₀))
        exact isFrameOfSection_restrict a v' t _ hU₀ _ hw₀ ht
      -- Transport the `v' ≫ a` data across `hv'_fac : v' ≫ a = u' ≫ a₁` and apply `chartCompare`.
      have hflat₁ : φ₁.Flat := Flat.SpecMap_iff.mp (inferInstance : Flat u')
      have hreg₁B : RingTheory.Sequence.IsWeaklyRegular B (List.ofFn (φ₁ ∘ g₁)) :=
        Stacks.AlgebraicGeometry.isWeaklyRegular_ofFn_map_of_flat φ₁ hflat₁ g₁ hg₁
      have hbj : b' j = b j := by rw [hb' j, hd, zero_smul, sub_zero]
      have haB_le : (u' ≫ a₁) ''ᵁ ⊤ ≤ Proj.basicOpen H (SymmetricAlgebra.ι R M (b j)) := by
        refine hU₁.trans ?_
        rw [ha₁_range]
        dsimp only
        rw [hbj]
      have hcompare : ∀ (c₁ c₂ : Spec B ⟶ P) [IsOpenImmersion c₁] [IsOpenImmersion c₂]
          (_ : c₁ = c₂)
          (k₀' : V[B, φ₀ ∘ g] ⟶ Spec (CommRingCat.of R))
          (sq₀'' : IsPullback k₀' quot[B, φ₀ ∘ g] σ c₁)
          (t₀' : (pullback c₁).obj T ≅ tilde (ModuleCat.of B B))
          (_ : IsFrameOfSection c₁ t₀'
            ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b)).choose.hom.val.app
              (op (c₁ ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) c₁ (φ₀ ∘ g))))
          (_ : IsSchemeAffineKoszulMap σ U0 T (φ₀ ∘ g) c₁ k₀' sq₀'' (structureSheafFrame k₀') t₀'
            (L[c₁].map τGlob))
          (k₁' : V[B, φ₁ ∘ g₁] ⟶ Spec (CommRingCat.of R))
          (sq₁'' : IsPullback k₁' quot[B, φ₁ ∘ g₁] σ c₂)
          (t₁' : (pullback c₂).obj T ≅ tilde (ModuleCat.of B B))
          (_ : IsFrameOfSection c₂ t₁'
            ((ExistsUnique.exists (projectiveSpaceDifferentialTwist n b')).choose.hom.val.app
              (op (c₂ ''ᵁ ⊤)) (affineChartWedge (projToSpec R M) c₂ (φ₁ ∘ g₁))))
          (τ' : L[c₂].obj (R[σ].obj ((D[Spec (CommRingCat.of R), -1]).obj U0)) ⟶
            L[c₂].obj ((D[P, -1 - (n : ℤ)]).obj T))
          (_ : IsSchemeAffineKoszulMap σ U0 T (φ₁ ∘ g₁) c₂ k₁' sq₁'' (structureSheafFrame k₁') t₁' τ')
          (_ : c₂ ''ᵁ ⊤ ≤ Proj.basicOpen H (SymmetricAlgebra.ι R M (b j))),
          L[c₂].map τGlob = τ' := by
        rintro c _ _ _ rfl k₀' sq₀'' t₀' ht₀' hρ₀' k₁' sq₁'' t₁' ht₁' τ' hτ' hle
        exact projectiveResidue_chartCompare n b b' j d hd hb' σ hσ c hle (φ₀ ∘ g) (φ₁ ∘ g₁)
          k₀' sq₀'' k₁' sq₁'' t₀' t₁' hreg₁B ht₀' ht₁' (L[c].map τGlob) τ' hρ₀' hτ'
      have hB_eq : L[u' ≫ a₁].map τGlob = τ₁B :=
        hcompare (v' ≫ a) (u' ≫ a₁) hv'_fac _ sq₀' (targetFrameRestrict v' a t) ht₀B_v hρB_v
          _ sq₁' (targetFrameRestrict u' a₁ t₁) ht₁B τ₁B hτ₁B haB_le
      -- Deduce `L[u'].map (L[a₁].map τGlob) = L[u'].map τ₁` from `hB_eq` via `derivedPullbackComp`.
      have hnat := (Scheme.Modules.derivedPullbackComp u' a₁).hom.naturality τGlob
      change L[u'].map (L[a₁].map τGlob) ≫ (Scheme.Modules.derivedPullbackComp u' a₁).hom.app _ =
        (Scheme.Modules.derivedPullbackComp u' a₁).hom.app _ ≫ L[u' ≫ a₁].map τGlob at hnat
      rw [hB_eq, ← hτ₁_comm] at hnat
      exact (cancel_mono ((Scheme.Modules.derivedPullbackComp u' a₁).hom.app _)).mp hnat

end HodgeAtoms
