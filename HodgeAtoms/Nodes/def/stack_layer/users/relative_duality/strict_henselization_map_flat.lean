module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.RingHom.Flat
public import TauCeti.RingTheory.StrictHenselization.Map
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.RingTheory.StrictHenselization.IndEtale
import TauCeti.RingTheory.Etale.Weakly
import TauCeti.RingTheory.TensorProduct.LiftEquiv

@[expose] public noncomputable section

namespace HodgeAtoms

universe u

/-- Flatness passes to strict henselizations: a flat ring homomorphism induces a flat map
of pointed étale colimits (strict henselizations when the pointing rings are separable
closures of residue fields), for a compatible square of pointing rings. -/
@[blueprint "strict_henselization_map_flat"]
theorem strictHenselization_map_flat {R S Ω Ψ : Type u} [CommRing R] [CommRing S]
    [CommRing Ω] [CommRing Ψ] [Algebra R Ω] [Algebra S Ψ]
    (f : R →+* S) (φ : Ω →+* Ψ)
    (hφ : φ.comp (algebraMap R Ω) = (algebraMap S Ψ).comp f)
    (hf : RingHom.Flat f) :
    RingHom.Flat (TauCeti.StrictHenselization.map f φ hφ) := by
  have stageFlat : ∀ E : TauCeti.StrictHenselization.Neighbourhood R Ω,
      RingHom.Flat ((TauCeti.StrictHenselization.map f φ hφ).comp
        (TauCeti.StrictHenselization.stage R Ω E).toRingHom) := by
    intro E
    have : Algebra.Etale R ↥E.obj.left :=
      TauCeti.StrictHenselization.Neighbourhood.etale R Ω E
    let : Algebra R S := f.toAlgebra
    have hfS : Module.Flat R S := hf
    let : Algebra R ↥(TauCeti.StrictHenselization.algebra S Ψ) :=
      ((algebraMap S ↥(TauCeti.StrictHenselization.algebra S Ψ)).comp f).toAlgebra
    let : IsScalarTower R S ↥(TauCeti.StrictHenselization.algebra S Ψ) :=
      IsScalarTower.of_algebraMap_eq' rfl
    let point : ↥E.obj.left →ₐ[R] ↥(TauCeti.StrictHenselization.algebra S Ψ) :=
      { ((TauCeti.StrictHenselization.map f φ hφ).comp
          (TauCeti.StrictHenselization.stage R Ω E).toRingHom) with
        commutes' := fun r => by
          simp [RingHom.algebraMap_toAlgebra,
            TauCeti.StrictHenselization.map_algebraMap] }
    let β : (TensorProduct R S ↥E.obj.left) →ₐ[S]
        ↥(TauCeti.StrictHenselization.algebra S Ψ) :=
      AlgHom.liftEquiv R S _ _ point
    have hα : RingHom.Flat (Algebra.TensorProduct.includeRight.toRingHom :
        ↥E.obj.left →+* TensorProduct R S ↥E.obj.left) := by
      have : Module.Flat R S := hfS
      have hleft : RingHom.Flat
          ((Algebra.TensorProduct.includeLeft : ↥E.obj.left →ₐ[R]
            TensorProduct R ↥E.obj.left S).toRingHom) :=
        RingHom.flat_algebraMap_iff.mpr inferInstance
      have hu : RingHom.Flat
          (Algebra.TensorProduct.comm R ↥E.obj.left S).toRingHom :=
        RingHom.Flat.of_bijective (AlgEquiv.bijective _)
      have heq : (Algebra.TensorProduct.comm R ↥E.obj.left S).toRingHom.comp
          (Algebra.TensorProduct.includeLeft : ↥E.obj.left →ₐ[R]
            TensorProduct R ↥E.obj.left S).toRingHom =
          Algebra.TensorProduct.includeRight.toRingHom := by
        ext e
        simp
      rw [← heq]
      exact RingHom.Flat.comp hleft hu
    have hβ : RingHom.Flat β.toRingHom := by
      let : Algebra (TensorProduct R S ↥E.obj.left)
          ↥(TauCeti.StrictHenselization.algebra S Ψ) := β.toRingHom.toAlgebra
      let : IsScalarTower S (TensorProduct R S ↥E.obj.left)
          ↥(TauCeti.StrictHenselization.algebra S Ψ) :=
        IsScalarTower.of_algebraMap_eq' (by
          ext s
          simp only [RingHom.comp_apply, RingHom.algebraMap_toAlgebra]
          exact (β.commutes s).symm)
      have hSB : Module.Flat S ↥(TauCeti.StrictHenselization.algebra S Ψ) :=
        inferInstance
      exact Algebra.WeaklyEtale.flat_iff.mpr hSB
    have hcomp : β.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom =
        (TauCeti.StrictHenselization.map f φ hφ).comp
          (TauCeti.StrictHenselization.stage R Ω E).toRingHom := by
      have h := AlgHom.liftEquiv_comp_includeRight (S := S) point
      exact congrArg AlgHom.toRingHom h
    rw [← hcomp]
    exact hα.comp hβ
  algebraize [TauCeti.StrictHenselization.map f φ hφ]
  refine Module.Flat.of_forall_isTrivialRelation fun {l f' x} hfx => ?_
  obtain ⟨E, y', hy'⟩ := TauCeti.StrictHenselization.exists_stage_family R Ω f'
  let := ((TauCeti.StrictHenselization.map f φ hφ).comp
    (TauCeti.StrictHenselization.stage R Ω E).toRingHom).toAlgebra
  have hE : Module.Flat ↥E.obj.left ↥(TauCeti.StrictHenselization.algebra S Ψ) :=
    stageFlat E
  have hrel : ∑ i, y' i • x i = 0 := by
    simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hy'] using hfx
  obtain ⟨n, a, z, hz, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  refine ⟨n, fun i t => TauCeti.StrictHenselization.stage R Ω E (a i t), z,
    fun i => ?_, fun t => ?_⟩
  · simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hz i
  · simpa [hy'] using congrArg (⇑(TauCeti.StrictHenselization.stage R Ω E)) (ha t)

end HodgeAtoms
