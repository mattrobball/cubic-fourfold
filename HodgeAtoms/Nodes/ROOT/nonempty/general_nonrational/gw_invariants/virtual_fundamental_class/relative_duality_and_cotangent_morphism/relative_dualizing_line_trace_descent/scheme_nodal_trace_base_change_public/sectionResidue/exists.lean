module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.residue

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.chartMap.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.exists.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.exists.unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.exists.restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derivedHomGlueClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.extVanishingChart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.baseChangeIsoOpenImmersion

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

/-- A section of a nodal family through the smooth locus has a residue class. -/
theorem exists_isSectionResidue {R : Type u} [CommRing R] {C : Scheme.{u}}
    (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f] (s : Spec (CommRingCat.of R) ⟶ C)
    (hs : s ≫ f = 𝟙 _) (hsm : ∀ x, s x ∈ f.smoothLocus) :
    ∃ ρ : R[s].obj (derivedStructureSheaf _) ⟶ (D[C, -1]).obj ω[f], IsSectionResidue f s ρ := by
  have : IsClosedImmersion (s ≫ f) := by rw [hs]; infer_instance
  have : IsClosedImmersion s := IsClosedImmersion.of_comp s f
  let Q : ∀ {B : CommRingCat.{u}} (a : Spec B ⟶ C), (L[a].obj (R[s].obj ((D[Spec (CommRingCat.of R), -1]).obj U[Spec (CommRingCat.of R)])) ⟶ L[a].obj ((D[C, -1 - (1 : ℕ)]).obj ω[f])) → Prop :=
    fun {B} a τ => ∃ _ : IsOpenImmersion a, ∃ (j : Spec B ⟶ f.smoothLocus.toScheme) (_ : IsOpenImmersion j)
      (e : a = j ≫ f.smoothLocus.ι) (t : B)
      (k : V[B, fun _ : Fin 1 => t] ⟶ Spec (CommRingCat.of R))
      (sq : IsPullback k quot[B, fun _ : Fin 1 => t] s a)
      (ℓ : (pullback a).obj ω[f] ≅ tilde (ModuleCat.of B B)),
      t ∈ nonZeroDivisors B ∧
      IsNodalFrameOfDifferential f j ((Scheme.Modules.pullbackCongr e.symm).app ω[f] ≪≫ ℓ) t ∧
      IsSchemeAffineKoszulMap s _ ω[f] (fun _ : Fin 1 => t) a k sq (structureSheafFrame k) ℓ τ
  have reg {B : CommRingCat.{u}} (t : B) (ht : t ∈ nonZeroDivisors B) :
      RingTheory.Sequence.IsWeaklyRegular B (List.ofFn (fun _ : Fin 1 => t)) := by
    rw [List.ofFn_succ, List.ofFn_zero, RingTheory.Sequence.isWeaklyRegular_singleton_iff,
      isSMulRegular_iff_right_eq_zero_of_smul]
    exact (mem_nonZeroDivisors_iff.mp ht).1
  have localMap {B : CommRingCat.{u}} (a : Spec B ⟶ C) [IsOpenImmersion a] (t : B)
      (k : V[B, fun _ : Fin 1 => t] ⟶ Spec (CommRingCat.of R))
      (sq : IsPullback k quot[B, fun _ : Fin 1 => t] s a)
      (ℓ : (pullback a).obj ω[f] ≅ tilde (ModuleCat.of B B)) (ht : t ∈ nonZeroDivisors B) :=
    (IsSchemeAffineKoszulMap.existsUnique s _ ω[f] (fun _ : Fin 1 => t) a k sq
      (structureSheafFrame k) ℓ (reg t ht)
      (isSchemeAffineBaseChangeMap_isIso_of_isOpenImmersion s _ _ a k sq (structureSheafFrame k))).exists
  obtain ⟨κ, hκ⟩ := exists_derivedHom_of_closed_charts s ((D[_, -1]).obj U[Spec (CommRingCat.of R)])
    ((D[C, -1 - (1 : ℕ)]).obj ω[f]) Q (fun _ _ h => h.choose)
    (by
      rintro B a τ τ' ⟨ha, h⟩ ⟨_, h'⟩
      exact sectionResidueChart_unique f s hs a τ τ' h h')
    (by
      rintro B B' a u hu τ τ' ⟨ha, h⟩ he
      exact ⟨inferInstance, sectionResidueChart_restrict f s hs a u τ τ' h he⟩)
    (by
      rintro B a τ ⟨ha, j, hj, e, t, k, sq, ℓ, ht, -⟩ n hn
      have : IsOpenImmersion k := by
        rw [← sq.isoPullback_hom_fst]
        exact IsOpenImmersion.comp _ _
      exact subsingleton_shiftedHom_of_chart s _ ω[f] (fun _ : Fin 1 => t) a k sq
        (structureSheafFrame k) ℓ (reg t ht) n hn)
    (by
      intro y
      obtain ⟨B, a, ha, z, hz, j, hj, e, t, k, sq, ℓ, ht, hℓ⟩ := sectionResidueChart_cover f s hs hsm y
      obtain ⟨τ, hτ⟩ := localMap a t k sq ℓ ht
      exact ⟨B, a, τ, z, ⟨ha, j, hj, e, t, k, sq, ℓ, ht, hℓ, hτ⟩, hz⟩)
  let α := (R[s].mapIso (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0
    (by decide)).symm.app U[Spec (CommRingCat.of R)])) ≪≫ (R[s].commShiftIso (1 : ℤ)).app _
  let β := ((DerivedCategory.singleFunctors C.Modules).shiftIso 1 (-1 - (1 : ℕ)) (-1)
    (by decide)).app ω[f]
  let ρ := (shiftFunctor _ (1 : ℤ)).preimage (α.inv ≫ κ ≫ β.inv)
  have eq : shiftedPushforwardMap s (by decide : 1 + (-1 : ℤ) = 0)
      (by decide : 1 + (-1 - (1 : ℕ) : ℤ) = -1) ρ = κ := by
    erw [shiftedPushforwardMap_eq, ← Category.assoc]
    change α.hom ≫ (shiftFunctor _ (1 : ℤ)).map ρ ≫ β.hom = κ
    simp [ρ]
    erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨ρ, (isSectionResidue_iff _ _ _).mpr ?_⟩
  intro B t j hj k sq ℓ ht hℓ
  obtain ⟨τ, hτ⟩ := localMap _ t k sq ℓ ht
  erw [isKoszulTraceDegreeZero_iff, eq, isSchemeAffineKoszulTrace_iff_map]
  have hf : IsNodalFrameOfDifferential f j
      ((Scheme.Modules.pullbackCongr (rfl : j ≫ f.smoothLocus.ι = _)).app ω[f] ≪≫ ℓ) t := by
    change IsNodalFrameOfDifferential f j (Iso.refl _ ≪≫ ℓ) t
    rw [Iso.refl_trans]
    exact hℓ
  erw [hκ _ τ ⟨inferInstance, j, hj, rfl, t, k, sq, ℓ, ht, hf, hτ⟩]
  exact hτ

end HodgeAtoms
