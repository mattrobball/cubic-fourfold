module
public import TauCeti.RingTheory.Node.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section
open CategoryTheory AlgebraicGeometry TauCeti NodeAlgebra
namespace HodgeAtoms

/-- Convert a pointed affine neighbourhood of the origin in the split node
to two coordinate functions and the augmentation along the section. -/
theorem bigJFixed_node_test {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (ψ : Spec (.of B) ⟶ Spec (.of (NodeAlgebra R 0)))
    (w : Spec (.of R) ⟶ Spec (.of B))
    (hψ : ψ ≫ Spec.algebraMap R (NodeAlgebra R 0) = Spec.algebraMap R B)
    (hw : w ≫ Spec.algebraMap R B = 𝟙 _)
    (ho : w ≫ ψ = Spec.map (CommRingCat.ofHom (NodeAlgebra.lift (0 : R) (0 : R) 0
      (by simp)).toRingHom)) :
    ∃ (σ : B →ₐ[R] R) (x y : B) (hxy : x*y = 0),
      Spec.map (CommRingCat.ofHom σ.toRingHom) = w ∧ σ x = 0 ∧ σ y = 0 ∧
      Spec.map (CommRingCat.ofHom (NodeAlgebra.lift (0 : R) x y
        (by rw [hxy,map_zero])).toRingHom) = ψ := by
  obtain ⟨f,rfl⟩ := Spec.map_surjective ψ
  obtain ⟨g,rfl⟩ := Spec.map_surjective w
  unfold Spec.algebraMap at hψ hw
  rw [← Spec.map_comp] at hψ ho hw
  rw [← Spec.map_id] at hw
  have hf (z : R) : f.hom (algebraMap R _ z) = algebraMap R B z :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hψ)) z
  let σ : B →ₐ[R] R :=
    { g.hom with
      commutes' := fun z =>
        DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hw)) z }
  let x := f.hom (coord (0 : R) 0)
  let y := f.hom (coord (0 : R) 1)
  have hxy : x*y = 0 := by
    unfold x y
    rw [← map_mul, coord_zero_mul_coord_one, hf, map_zero]
  have h (i : Fin 2) : σ (f.hom (coord (0 : R) i)) = 0 := by
    have hi := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective ho))
      (coord (0 : R) i)
    exact hi.trans (by change NodeAlgebra.lift (0 : R) (0 : R) 0 _ _ = _; fin_cases i <;> simp)
  refine ⟨σ,x,y,hxy,rfl,h 0,h 1,?_⟩
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply NodeAlgebra.ringHom_ext
  · intro z
    exact ((NodeAlgebra.lift (0 : R) x y (by rw [hxy,map_zero])).commutes z).trans (hf z).symm
  · exact lift_coord _ _ _ _ 0
  · exact lift_coord _ _ _ _ 1

end HodgeAtoms
