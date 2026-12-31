module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import Hironaka.Algebra.SymmetricAlgebra.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_affine_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_module_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.symmetric_chart_transport

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles
open scoped SymmetricAlgebra

namespace HodgeAtoms.Stack

universe u

/-- Affine charts of the expansion over Spec R, written over R itself. -/
theorem expansionSheaf_specCharts {R : Type u} [CommRing R]
    (I J : (Spec (CommRingCat.of R)).IdealSheafData)
    [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    {M : Type u} [AddCommGroup M] [Module R M]
    (c : M ≃ₗ[R] expansionModule R
      ((I.sections ⊤).comap (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)
      ((J.sections ⊤).comap (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)) :
    let X := Spec (CommRingCat.of R)
    let B := fun s : M => SymmetricAlgebra R M ⧸ Ideal.span {SymmetricAlgebra.ι R M s - 1}
    ∃ j : ∀ s : M, Spec (CommRingCat.of (B s)) ⟶ projectiveBundle X (expansionSheaf X I J),
      (∀ s, IsOpenImmersion (j s)) ∧
      (∀ s, j s ≫ projectiveBundle.projection X (expansionSheaf X I J) =
        Spec.map (CommRingCat.ofHom (algebraMap R (B s)))) ∧
      ∀ a b : M, Submodule.span R ({a, b} : Set M) = ⊤ →
        ∀ x, x ∈ Set.range (j a) ∨ x ∈ Set.range (j b) := by
  intro X B
  let S := Γ(X, ⊤)
  let e : R ≃+* S := (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
  let _ := RingHomInvPair.of_ringEquiv e
  let _ := RingHomInvPair.of_ringEquiv_symm e
  let N := expansionModule S (I.sections ⊤) (J.sections ⊤)
  obtain ⟨T, _⟩ := expansionModule_semilinearEquiv (e : R →+* S) (I.sections ⊤) (J.sections ⊤)
  let E : M ≃ₛₗ[(e : R →+* S)] N := c.trans T
  obtain ⟨j, hj, hp, hc⟩ := expansionSheaf_affineCharts I J (LinearEquiv.refl S N)
  let C := fun t : N => SymmetricAlgebra S N ⧸ Ideal.span {SymmetricAlgebra.ι S N t - 1}
  let p := projectiveBundle.projection X (expansionSheaf X I J)
  have charts (s : M) :
      ∃ k : Spec (CommRingCat.of (C (E s))) ≅ Spec (CommRingCat.of (B s)),
        j (E s) ≫ p = k.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (B s))) := by
    obtain ⟨φ, hφ, _⟩ := symmetricChart_semilinearEquiv (e : R →+* S) E s
    refine ⟨Scheme.Spec.mapIso φ.toCommRingCatIso.op, ?_⟩
    have hh : j (E s) ≫ p ≫ X.isoSpec.hom =
        Spec.map (CommRingCat.ofHom (algebraMap S (C (E s)))) := hp (E s)
    have hring : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
          CommRingCat.ofHom (R := S) (S := C (E s)) (algebraMap S (C (E s))) =
        CommRingCat.ofHom (algebraMap R (B s)) ≫ φ.toCommRingCatIso.hom := by
      ext r
      exact (hφ r).symm
    change j (E s) ≫ p = Spec.map φ.toCommRingCatIso.hom ≫ _
    calc
      _ = (j (E s) ≫ p ≫ X.isoSpec.hom) ≫ X.isoSpec.inv := by
        rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = _ := by
        rw [hh, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, hring, Spec.map_comp]
  choose k hk using charts
  refine ⟨fun s => (k s).inv ≫ j (E s), fun s => ?_, fun s => ?_, ?_⟩
  · have := hj (E s)
    infer_instance
  · rw [Category.assoc, hk, Iso.inv_hom_id_assoc]
  · intro a b hab x
    have hspan := congrArg (Submodule.map E.toLinearMap) hab
    rw [Submodule.map_span, Set.image_pair, Submodule.map_top,
      LinearMap.range_eq_top.mpr E.surjective] at hspan
    have lift (s : M) (h : x ∈ Set.range (j (E s))) :
        x ∈ Set.range ((k s).inv ≫ j (E s)) := by
      obtain ⟨y, rfl⟩ := h
      refine ⟨(k s).hom y, ?_⟩
      rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]
    exact (hc (E a) (E b) hspan x).imp (lift a) (lift b)

end HodgeAtoms.Stack
