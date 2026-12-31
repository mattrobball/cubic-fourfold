module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.RamificationAlgebraicClosure

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Every closed point of a scheme locally of finite type over `Spec ℂ` is the image of a
section over `Spec ℂ`. -/
theorem exists_section_closedPoint {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType f] (p : X) (hp : IsClosed ({p} : Set X)) :
    ∃ t : Spec (.of ℂ) ⟶ X, t ≫ f = 𝟙 _ ∧ t (IsLocalRing.closedPoint ℂ) = p := by
  letI : X.Over (Spec (.of ℂ)) := ⟨f⟩
  letI : Algebra ℂ (X.residueField p) :=
    ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop ≫ X.Γevaluation p).hom.toAlgebra
  have hfin : Module.Finite ℂ (X.residueField p) :=
    Stacks.AlgebraicGeometry.residueField_finite_of_closed_point ℂ f p hp
  have hint : Algebra.IsIntegral ℂ (X.residueField p) :=
    Algebra.IsIntegral.of_finite ℂ (X.residueField p)
  have hbij : Function.Bijective (algebraMap ℂ (X.residueField p)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : ℂ ≃+* X.residueField p := RingEquiv.ofBijective (algebraMap ℂ (X.residueField p)) hbij
  let t : Spec (.of ℂ) ⟶ X :=
    Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ X.fromSpecResidueField p
  have hover : (X ↘ Spec (.of ℂ)) = f := rfl
  refine ⟨t, ?_, ?_⟩
  · have hmap : @algebraMap ℂ (X.residueField p) _ _
          (Scheme.residueFieldBaseAlgebra ℂ X p) =
        ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ f.appTop ≫ X.Γevaluation p).hom := by
      rw [Scheme.residueFieldBaseAlgebra_eq_compHom, hover]
      ext c
      simp [Algebra.compHom_algebraMap_apply]
    have h1 : X.fromSpecResidueField p ≫ f =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (X.residueField p))) := by
      have h0 := AlgebraicGeometry.Scheme.fromSpecResidueField_comp_over ℂ X p
      rw [hover, hmap] at h0
      simpa [RingHom.algebraMap_toAlgebra] using h0
    rw [show t ≫ f =
        Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
          (X.fromSpecResidueField p ≫ f) from Category.assoc _ _ _, h1, ← Spec.map_comp]
    have he : CommRingCat.ofHom (algebraMap ℂ (X.residueField p)) ≫
        CommRingCat.ofHom e.symm.toRingHom = 𝟙 (CommRingCat.of ℂ) := by
      apply CommRingCat.hom_ext
      ext c
      change e.symm (algebraMap ℂ (X.residueField p) c) = c
      have hc : e c = algebraMap ℂ (X.residueField p) c :=
        RingEquiv.ofBijective_apply (algebraMap ℂ (X.residueField p)) hbij c
      rw [← hc]
      exact e.symm_apply_apply c
    rw [he, Spec.map_id]
  · change X.fromSpecResidueField p
      (Spec.map (CommRingCat.ofHom e.symm.toRingHom) (IsLocalRing.closedPoint ℂ)) = p
    exact Scheme.fromSpecResidueField_apply p _

/-- The normalization of a component of a prestable curve over an algebraically closed field
maps the generic point of the normalization to the generic point of the component. -/
theorem fromNormalization_genericPoint {K : Type u} [Field K] [IsAlgClosed K]
    {D : Scheme.{u}} (ρ : D ⟶ Spec (.of K)) [PrestableFamily ρ]
    (v : Set D) (hv : v ∈ irreducibleComponents D) :
    (D.fromSpecResidueField hv.1.genericPoint).fromNormalization
        (genericPoint (D.fromSpecResidueField hv.1.genericPoint).normalization) =
      hv.1.genericPoint := by
  set η : D := hv.1.genericPoint with hηdef
  set g := D.fromSpecResidueField η with hgdef
  set ν := g.fromNormalization with hνdef
  have hgen : IsGenericPoint (g.toNormalization default) Set.univ := by
    have hd := g.toNormalization.denseRange
    rw [IsGenericPoint]
    have hrange : Set.range ⇑g.toNormalization.base =
        {g.toNormalization default} := by
      ext y
      constructor
      · rintro ⟨s, rfl⟩
        rw [Set.mem_singleton_iff]
        congr 1
        exact Subsingleton.elim s default
      · intro hy
        rw [Set.mem_singleton_iff] at hy
        exact ⟨default, hy.symm⟩
    rw [← hrange]
    exact hd.closure_range
  have h1 : g.toNormalization default = genericPoint g.normalization :=
    hgen.eq (genericPoint_spec _)
  rw [← h1, ← Scheme.Hom.comp_apply, Scheme.Hom.toNormalization_fromNormalization]
  exact Scheme.fromSpecResidueField_apply η default

/-- The normalization of a component of a prestable curve over an algebraically closed field
maps into that component. -/
theorem fromNormalization_range_subset {K : Type u} [Field K] [IsAlgClosed K]
    {D : Scheme.{u}} (ρ : D ⟶ Spec (.of K)) [PrestableFamily ρ]
    (v : Set D) (hv : v ∈ irreducibleComponents D) :
    ∀ y : (D.fromSpecResidueField hv.1.genericPoint).normalization,
      (D.fromSpecResidueField hv.1.genericPoint).fromNormalization y ∈ v := by
  set η : D := hv.1.genericPoint with hηdef
  set g := D.fromSpecResidueField η with hgdef
  set ν := g.fromNormalization with hνdef
  have hνξ : ν (genericPoint g.normalization) = η :=
    fromNormalization_genericPoint ρ v hv
  intro y
  have hsp : η ⤳ ν y := by
    have h1 : genericPoint g.normalization ⤳ y :=
      (genericPoint_spec _).specializes (Set.mem_univ y)
    have h2 := h1.map ν.continuous
    rwa [hνξ] at h2
  have hmem := specializes_iff_mem_closure.mp hsp
  rwa [hv.1.closure_genericPoint (isClosed_of_mem_irreducibleComponents v hv)] at hmem

end HodgeAtoms.Stack
