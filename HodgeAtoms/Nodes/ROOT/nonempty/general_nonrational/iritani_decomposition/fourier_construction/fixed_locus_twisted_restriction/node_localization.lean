module
public import TauCeti.RingTheory.Node.BaseChange
public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange

public section
open TauCeti TauCeti.NodeAlgebra
open scoped TensorProduct
namespace HodgeAtoms

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- A flat formally étale node chart in a ring over a localized base
remains flat and formally étale on replacing the model by the localized
model, with exactly the same two coordinates. -/
theorem bigJFixed_node_localization {R L B : Type} [CommRing R] [CommRing L] [CommRing B]
    [Algebra R L] (M : Submonoid R) [IsLocalization M L]
    [Algebra R B] [Algebra L B] [IsScalarTower R L B] (a : R)
    (f : NodeAlgebra R a →ₐ[R] B) (he : f.toRingHom.FormallyEtale) (hf : f.toRingHom.Flat) :
    let b := algebraMap R L a
    ∃ g : NodeAlgebra L b →ₐ[L] B, g.toRingHom.FormallyEtale ∧ g.toRingHom.Flat ∧
      ∀ i, g (coord b i) = f (coord a i) := by
  intro b
  let A := NodeAlgebra R a
  let C := NodeAlgebra L b
  let m : A →+* C := mapRingHom (algebraMap R L) (show algebraMap R L a = b from rfl)
  let : Algebra A C := m.toAlgebra
  let N := Algebra.algebraMapSubmonoid A M
  have ht : IsLocalization N (L ⊗[R] A) := by
    apply (Algebra.isLocalization_iff_isPushout M L).mpr
    rw [Algebra.IsPushout.comm]
    infer_instance
  let e : L ⊗[R] A ≃ₐ[A] C :=
    AlgEquiv.ofCommutes (e := (baseChange (S := L) a).toRingEquiv) (by
      intro u
      change baseChange a ((1 : L) ⊗ₜ[R] u) = m u
      rw [baseChange_tmul,one_smul])
  have hl : IsLocalization N C := IsLocalization.isLocalization_of_algEquiv N e
  have hu : m.FormallyUnramified :=
    (RingHom.formallyUnramified_algebraMap (R := A) (S := C)).mpr
      (Algebra.FormallyUnramified.of_isLocalization N)
  have h : f (coord a 0) * f (coord a 1) = algebraMap L B b := by
    rw [← map_mul,coord_zero_mul_coord_one,f.commutes,IsScalarTower.algebraMap_apply R L B]
  let g : C →ₐ[L] B := lift b _ _ h
  have hg (i) : g (coord b i) = f (coord a i) := by
    unfold g
    rw [lift_coord]
    fin_cases i <;> rfl
  have hc : g.toRingHom.comp m = f.toRingHom := by
    apply NodeAlgebra.ringHom_ext
    · intro r
      change g (m (algebraMap R A r)) = f (algebraMap R A r)
      unfold m A
      rw [mapRingHom_algebraMap,g.commutes,f.commutes,← IsScalarTower.algebraMap_apply]
    · exact (congrArg g (mapRingHom_coord (algebraMap R L) (q := a) rfl 0)).trans (hg 0)
    · exact (congrArg g (mapRingHom_coord (algebraMap R L) (q := a) rfl 1)).trans (hg 1)
  refine ⟨g,RingHom.FormallyEtale.of_comp hu (by rw [hc]; exact he),?_,hg⟩
  let : Algebra A B := f.toRingHom.toAlgebra
  let : Algebra C B := g.toRingHom.toAlgebra
  have : IsScalarTower A C B := IsScalarTower.of_algebraMap_eq' hc.symm
  exact (Module.flat_iff_of_isLocalization C N B).mpr hf

end HodgeAtoms
