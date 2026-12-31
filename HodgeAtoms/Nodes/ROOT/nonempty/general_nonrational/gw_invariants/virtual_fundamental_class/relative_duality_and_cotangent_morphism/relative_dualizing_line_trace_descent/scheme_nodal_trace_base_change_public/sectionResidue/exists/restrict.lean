module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.residue

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.chartMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.exists.restrict.helpers
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange
import StacksFrontier.AlgebraicGeometry.Flatness.QuotientBaseChange
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.RegularOpenIndependence

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pullbackComp derivedStructureSheaf
  derivedPushforwardCompIso)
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
local notation "U[" X "]" => SheafOfModules.unit (X).ringCatSheaf


/-- Restriction of a differential presentation to a smaller affine open. -/
theorem sectionResidueChart_restrict {R : Type u} [CommRing R] {C : Scheme.{u}}
    (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f] (s : Spec (CommRingCat.of R) ⟶ C)
    (hs : s ≫ f = 𝟙 _) {B : CommRingCat.{u}} (a : Spec B ⟶ C) [IsOpenImmersion a]
    {B' : CommRingCat.{u}} (u : Spec B' ⟶ Spec B) [IsOpenImmersion u]
    (τ : L[a].obj (R[s].obj ((D[Spec (CommRingCat.of R), -1]).obj U[Spec (CommRingCat.of R)])) ⟶ L[a].obj ((D[C, -1 - (1 : ℕ)]).obj ω[f]))
    (τ' : L[u ≫ a].obj (R[s].obj ((D[Spec (CommRingCat.of R), -1]).obj U[Spec (CommRingCat.of R)])) ⟶ L[u ≫ a].obj ((D[C, -1 - (1 : ℕ)]).obj ω[f]))
    (h : ∃ (j : Spec B ⟶ f.smoothLocus.toScheme) (_ : IsOpenImmersion j)
      (e : a = j ≫ f.smoothLocus.ι) (t : B)
      (k : V[B, fun _ : Fin 1 => t] ⟶ Spec (CommRingCat.of R))
      (sq : IsPullback k quot[B, fun _ : Fin 1 => t] s a)
      (ℓ : (pullback a).obj ω[f] ≅ tilde (ModuleCat.of B B)),
      t ∈ nonZeroDivisors B ∧
      IsNodalFrameOfDifferential f j ((Scheme.Modules.pullbackCongr e.symm).app ω[f] ≪≫ ℓ) t ∧
      IsSchemeAffineKoszulMap s _ ω[f] (fun _ : Fin 1 => t) a k sq (structureSheafFrame k) ℓ τ)
    (he : L[u].map τ ≫ (Scheme.Modules.derivedPullbackComp u a).hom.app ((D[C, -1 - (1 : ℕ)]).obj ω[f]) =
      (Scheme.Modules.derivedPullbackComp u a).hom.app (R[s].obj ((D[Spec (CommRingCat.of R), -1]).obj U[Spec (CommRingCat.of R)])) ≫ τ') :
    ∃ (j : Spec B' ⟶ f.smoothLocus.toScheme) (_ : IsOpenImmersion j)
      (e : (u ≫ a) = j ≫ f.smoothLocus.ι) (t : B')
      (k : V[B', fun _ : Fin 1 => t] ⟶ Spec (CommRingCat.of R))
      (sq : IsPullback k quot[B', fun _ : Fin 1 => t] s (u ≫ a))
      (ℓ : (pullback (u ≫ a)).obj ω[f] ≅ tilde (ModuleCat.of B' B')),
      t ∈ nonZeroDivisors B' ∧
      IsNodalFrameOfDifferential f j ((Scheme.Modules.pullbackCongr e.symm).app ω[f] ≪≫ ℓ) t ∧
      IsSchemeAffineKoszulMap s _ ω[f] (fun _ : Fin 1 => t) (u ≫ a) k sq (structureSheafFrame k) ℓ τ' := by
  obtain ⟨φ, rfl⟩ : ∃ φ : B →+* B', Spec.map (CommRingCat.ofHom φ) = u :=
    ⟨(Spec.preimage u).hom, Spec.map_preimage u⟩
  obtain ⟨j, hj, e, t, k, sq, ℓ, ht, hdiff, hkosz⟩ := h
  let u' : Spec B' ⟶ Spec B := Spec.map (CommRingCat.ofHom φ)
  have hreg : RingTheory.Sequence.IsWeaklyRegular B (List.ofFn (fun _ : Fin 1 => t)) := by
    rw [List.ofFn_succ, List.ofFn_zero, RingTheory.Sequence.isWeaklyRegular_singleton_iff,
      isSMulRegular_iff_right_eq_zero_of_smul]
    exact (mem_nonZeroDivisors_iff.mp ht).1
  have hflat : φ.Flat := Flat.SpecMap_iff.mp (inferInstance : Flat u')
  have hreg' := Stacks.AlgebraicGeometry.isWeaklyRegular_ofFn_map_of_flat φ hflat
    (fun _ : Fin 1 => t) hreg
  have ht' : φ t ∈ nonZeroDivisors B' := by
    rw [List.ofFn_succ, List.ofFn_zero, RingTheory.Sequence.isWeaklyRegular_singleton_iff,
      isSMulRegular_iff_right_eq_zero_of_smul] at hreg'
    exact mem_nonZeroDivisors_iff.mpr ⟨hreg', fun x hx => hreg' x (by rw [smul_eq_mul, mul_comm]; exact hx)⟩
  let I : Ideal B := Ideal.span (Set.range (dotProductEquiv B (Fin 1) (fun _ : Fin 1 => t)))
  let I' : Ideal B' := Ideal.span (Set.range (dotProductEquiv B' (Fin 1) (φ ∘ fun _ : Fin 1 => t)))
  have hsI : I' = I.map φ := by
    dsimp only [I, I']
    rw [koszulSequenceIdeal_eq_functionalRange, koszulSequenceIdeal_eq_functionalRange]
    simp only [Ideal.map_ofList, List.map_ofFn]
  have hI : I ≤ I'.comap φ := hsI ▸ Ideal.le_comap_map
  let q : V[B', fun _ : Fin 1 => φ t] ⟶ V[B, fun _ : Fin 1 => t] :=
    Spec.map (CommRingCat.ofHom (Ideal.quotientMap I' φ hI))
  have sq0_aux : ∀ (J : Ideal B') (hJ : I ≤ J.comap φ), J = I.map φ →
      IsPullback (Spec.map (CommRingCat.ofHom (Ideal.quotientMap J φ hJ)))
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) u' := by
    rintro J hJ rfl
    exact (Stacks.Flatness.isPullback_SpecMap_quotient (CommRingCat.ofHom φ) I).flip
  have sq0 : IsPullback q quot[B', fun _ : Fin 1 => φ t] quot[B, fun _ : Fin 1 => t] u' :=
    sq0_aux I' hI hsI
  have sq' : IsPullback (q ≫ k) quot[B', fun _ : Fin 1 => φ t] s (u' ≫ a) :=
    sq0.paste_horiz sq
  have hkosz' := IsSchemeAffineKoszulMap.restrict s _ ω[f] φ (fun _ : Fin 1 => t) hI a k sq
    (structureSheafFrame k) ℓ sq' hreg τ τ' he hkosz
  rw [lineFrameRestrict_structureSheafFrame] at hkosz'
  have e' : u' ≫ a = (u' ≫ j) ≫ f.smoothLocus.ι := by
    rw [e, Category.assoc]
  have hU : (u' ≫ j) ''ᵁ ⊤ ≤ j ''ᵁ ⊤ := by
    rintro x ⟨y, -, rfl⟩
    exact ⟨u' y, trivial, rfl⟩
  have hdiff' : IsNodalFrameOfDifferential f (u' ≫ j)
      ((Scheme.Modules.pullbackCongr e'.symm).app ω[f] ≪≫ targetFrameRestrict u' a ℓ) (φ t) := by
    rw [isNodalFrameOfDifferential_iff] at hdiff ⊢
    rw [targetFrameRestrict_pullbackComp_congr f.smoothLocus.ι u' j a e e' ω[f] ℓ]
    have hw : ((pullback f.smoothLocus.ι).obj ω[f]).presheaf.map (homOfLE hU).op
        ((schemeNodalDualizingLine_smoothLocusIso (𝟙 _) f f (Category.comp_id f)).inv.val.app
          (op (j ''ᵁ ⊤)) (affineChartDifferential (f.smoothLocus.ι ≫ f) j t)) =
        (schemeNodalDualizingLine_smoothLocusIso (𝟙 _) f f (Category.comp_id f)).inv.val.app
          (op ((u' ≫ j) ''ᵁ ⊤)) (affineChartDifferential (f.smoothLocus.ι ≫ f) (u' ≫ j) (φ t)) := by
      rw [← affineChartDifferential_restrict (f.smoothLocus.ι ≫ f) φ j t hU]
      exact (PresheafOfModules.naturality_apply
        (schemeNodalDualizingLine_smoothLocusIso (𝟙 _) f f (Category.comp_id f)).inv.val
        (homOfLE hU).op (affineChartDifferential (f.smoothLocus.ι ≫ f) j t)).symm
    exact isFrameOfSection_restrict j u'
      ((pullbackComp j f.smoothLocus.ι).app ω[f] ≪≫ (Scheme.Modules.pullbackCongr e.symm).app ω[f] ≪≫ ℓ)
      _ hU _ hw (by simpa only [Iso.trans_assoc] using hdiff)
  exact ⟨u' ≫ j, inferInstance, e', φ t, q ≫ k, sq', targetFrameRestrict u' a ℓ, ht', hdiff', hkosz'⟩

end HodgeAtoms
