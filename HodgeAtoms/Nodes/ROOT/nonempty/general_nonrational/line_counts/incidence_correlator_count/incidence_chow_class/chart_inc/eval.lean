module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod
public import Mathlib.Algebra.Category.Ring.Topology
import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.GroupTheory.Complement
import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Coalgebra.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.Sheaves.Abelian
import TauCeti.AlgebraicGeometry.Chow.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.Data.Finsupp.Weight


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

open HodgeAtoms.LineIncidence

attribute [local instance] MvPolynomial.gradedAlgebra



lemma openImmersion_appLE_isIso {X : Scheme.{0}} {R : Type} [CommRing R]
    (φ : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion φ]
    (hUle : ⊤ ≤ φ ⁻¹ᵁ φ.opensRange) :
    IsIso (φ.appLE φ.opensRange ⊤ hUle) := by
  have hUeq : φ ''ᵁ ⊤ = φ.opensRange := by ext x; simp
  have hAppIso : φ.appLE φ.opensRange ⊤ hUle =
      X.presheaf.map (eqToHom hUeq).op ≫ (φ.appIso ⊤).hom := by
    have hTop : ⊤ ≤ φ ⁻¹ᵁ (φ ''ᵁ ⊤) := fun x _ => ⟨x, Set.mem_univ x, rfl⟩
    have h2 : (φ.appIso ⊤).hom = φ.appLE (φ ''ᵁ ⊤) ⊤ hTop := by
      rw [Scheme.Hom.appIso_hom]; rfl
    rw [h2]
    exact (Scheme.Hom.map_appLE φ hTop
      (eqToHom hUeq : φ ''ᵁ ⊤ ⟶ φ.opensRange).op).symm
  rw [hAppIso]; infer_instance

lemma openImmersion_isoOpensRange_isoSpec
    {X : Scheme.{0}} {R : Type} [CommRing R]
    (φ : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion φ]
    (hAff : IsAffineOpen φ.opensRange) (hUle : ⊤ ≤ φ ⁻¹ᵁ φ.opensRange) :
    φ.isoOpensRange.hom ≫ hAff.isoSpec.hom =
      Spec.map (φ.appLE φ.opensRange ⊤ hUle ≫ (Scheme.ΓSpecIso (.of R)).hom) := by
  have hToSpec : (Spec (.of R)).toSpecΓ = Spec.map (Scheme.ΓSpecIso (.of R)).hom := by
    calc (Spec (.of R)).toSpecΓ
        = ((Spec (.of R)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of R)).inv) ≫
            Spec.map (Scheme.ΓSpecIso (.of R)).hom := by
          rw [Category.assoc, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.comp_id]
      _ = Spec.map (Scheme.ΓSpecIso (.of R)).hom := by
          rw [toSpecΓ_SpecMap_ΓSpecIso_inv, Category.id_comp]
  have hIotaLe : ⊤ ≤ φ.opensRange.ι ⁻¹ᵁ φ.opensRange := fun x _ => x.2
  have hIotaApp : φ.opensRange.ι.appLE φ.opensRange ⊤ hIotaLe = φ.opensRange.topIso.inv := by
    rw [Scheme.Opens.topIso_inv, Scheme.Hom.appLE]
    simp only [Scheme.Opens.ι_app]
    erw [← Functor.map_comp]; rfl
  have hApp : φ.opensRange.topIso.inv ≫ φ.isoOpensRange.hom.appTop = φ.appLE φ.opensRange ⊤ hUle := by
    rw [← hIotaApp]
    have hComp := Scheme.Hom.appLE_comp_appLE φ.isoOpensRange.hom φ.opensRange.ι
      φ.opensRange ⊤ ⊤ hIotaLe le_rfl
    have hFac : φ.isoOpensRange.hom ≫ φ.opensRange.ι = φ := φ.isoOpensRange_hom_ι
    refine hComp.trans ?_
    generalize_proofs h1
    revert h1
    rw [hFac]
    intro _; rfl
  change φ.isoOpensRange.hom ≫ φ.opensRange.toScheme.toSpecΓ ≫ Spec.map φ.opensRange.topIso.inv = _
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp,
    hApp, hToSpec, ← Spec.map_comp]



end HodgeAtoms.IncidenceChowClass
end
end
