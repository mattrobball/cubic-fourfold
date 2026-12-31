module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Topology.Order.Basic
import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- Transport of the projective isomorphism: if the base-changed graded map `f`
commutes with the coefficient projections and its `Proj` morphism is an isomorphism,
then the base change of Hironaka's affine chart morphism is an isomorphism. -/
@[blueprint "blowup_affine_chart_conormal_comparison_transport"]
theorem HodgeAtoms.blowup_affine_chart_conormal_comparison_transport
    {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    let A := Γ(X, U)
    let J := I.ideal U
    let S := A ⧸ J
    let σ := SymmetricAlgebra.grading A Γ(I.toModules, U)
    let ρ := reesAlgebra.grading J
    ∀ (f : (fun n ↦ (σ n).baseChange S) →+*ᵍ (fun n ↦ (ρ n).baseChange S))
      (hirr : HomogeneousIdeal.irrelevant (fun n ↦ (ρ n).baseChange S) ≤
        HomogeneousIdeal.map f (HomogeneousIdeal.irrelevant (fun n ↦ (σ n).baseChange S)))
      (hcomm : Proj.map f hirr ≫ Proj.baseChangeProjection σ S =
        Proj.baseChangeProjection ρ S ≫ (I.blowUpChart U))
      (hsc : Proj.map f hirr ≫ Proj.toSpecCoeff (fun n ↦ (σ n).baseChange S) =
        Proj.toSpecCoeff (fun n ↦ (ρ n).baseChange S))
      (hProjIso : IsIso (Proj.map f hirr)),
      IsIso (pullback.map (affineBlowUp.π J)
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))
        (affineProjectiveBundle.π A Γ(I.toModules, U))
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))
        (I.blowUpChart U) (𝟙 _) (𝟙 _)
        (by rw [I.blowUpChart_π, Category.comp_id])
        (by rw [Category.comp_id, Category.id_comp])) := by
  intro A J S σ ρ f hirr hcomm hsc hProjIso
  have hπρ : affineBlowUp.π J = Proj.toSpecCoeff ρ := by
    rw [Proj.toSpecCoeff_def]
    congr 2
  have hπσ : affineProjectiveBundle.π A Γ(I.toModules, U) = Proj.toSpecCoeff σ := by
    rw [Proj.toSpecCoeff_def]
    congr 2
  have hq : Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) =
      Spec.map (CommRingCat.ofHom (algebraMap A S)) := by
    congr 1
  set q' := Spec.map (CommRingCat.ofHom (algebraMap A S)) with hq'
  set m := pullback.map (affineBlowUp.π J)
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))
    (affineProjectiveBundle.π A Γ(I.toModules, U))
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))
    (I.blowUpChart U) (𝟙 _) (𝟙 _)
    (by rw [I.blowUpChart_π, Category.comp_id])
    (by rw [Category.comp_id, Category.id_comp]) with hm
  set eS := Proj.baseChangeIso ρ S with heS
  set eT := Proj.baseChangeIso σ S with heT
  set eyS := pullback.congrHom hπρ hq with heyS
  set eyT := pullback.congrHom hπσ hq with heyT
  set m' := pullback.map (Proj.toSpecCoeff ρ) q' (Proj.toSpecCoeff σ) q'
    (I.blowUpChart U) (𝟙 _) (𝟙 _)
    (by
      have h1 : I.blowUpChart U ≫ Proj.toSpecCoeff σ = Proj.toSpecCoeff ρ := by
        calc I.blowUpChart U ≫ Proj.toSpecCoeff σ
            = I.blowUpChart U ≫ affineProjectiveBundle.π A Γ(I.toModules, U) := by rw [hπσ]
          _ = affineBlowUp.π J := by rw [I.blowUpChart_π]
          _ = Proj.toSpecCoeff ρ := hπρ
      rw [Category.comp_id]
      exact h1.symm)
    (by rw [Category.comp_id, Category.id_comp]) with hm'
  have hmm : eyS.hom ≫ m' = m ≫ eyT.hom := by
    simp only [heyS, heyT, hm, hm', pullback.congrHom_hom]
    rw [pullback.map_comp, pullback.map_comp]
    simp only [Category.id_comp, Category.comp_id]
    rfl
  have hm'_fst : m' ≫ pullback.fst (Proj.toSpecCoeff σ) q' =
      pullback.fst (Proj.toSpecCoeff ρ) q' ≫ I.blowUpChart U := by
    simp [hm']
  have hm'_snd : m' ≫ pullback.snd (Proj.toSpecCoeff σ) q' =
      pullback.snd (Proj.toSpecCoeff ρ) q' := by
    simp [hm']
  have heS_fst : eS.hom ≫ pullback.fst (Proj.toSpecCoeff ρ) q' =
      Proj.baseChangeProjection ρ S := by
    rw [heS]
    exact Proj.baseChangeIso_hom_fst ρ S
  have heT_fst : eT.hom ≫ pullback.fst (Proj.toSpecCoeff σ) q' =
      Proj.baseChangeProjection σ S := by
    rw [heT]
    exact Proj.baseChangeIso_hom_fst σ S
  have heS_snd : eS.hom ≫ pullback.snd (Proj.toSpecCoeff ρ) q' =
      Proj.toSpecCoeff (fun n ↦ (ρ n).baseChange S) := by
    rw [heS]
    exact Proj.baseChangeIso_hom_snd ρ S
  have heT_snd : eT.hom ≫ pullback.snd (Proj.toSpecCoeff σ) q' =
      Proj.toSpecCoeff (fun n ↦ (σ n).baseChange S) := by
    rw [heT]
    exact Proj.baseChangeIso_hom_snd σ S
  have heq : eS.hom ≫ m' = Proj.map f hirr ≫ eT.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, hm'_fst, ← Category.assoc, heS_fst, ← hcomm, Category.assoc, heT_fst]
    · rw [Category.assoc, hm'_snd, heS_snd, ← hsc, ← heT_snd, Category.assoc]
  have h2 : IsIso (Proj.map f hirr ≫ eT.hom) := IsIso.comp_isIso' hProjIso eT.isIso_hom
  haveI : IsIso eS.hom := eS.isIso_hom
  haveI : IsIso (Proj.map f hirr ≫ eT.hom) := h2
  have h3 : IsIso m' := IsIso.of_isIso_fac_left heq
  have hm_eq : m = (eyS.hom ≫ m') ≫ eyT.inv := by
    rw [hmm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hm_eq]
  exact IsIso.comp_isIso' (IsIso.comp_isIso' eyS.isIso_hom h3) eyT.isIso_inv

end
