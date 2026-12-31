module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.split_extension
public import TauCeti.RingTheory.Node.Branches
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti TauCeti.NodeAlgebra
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Base change the nodal chart along the coefficient map induced by
a lift killing the coordinates. The resulting chart is étale over a
split model and admits a retraction above its origin. -/
theorem bigJFixed_split_retraction {L B R : Type} [CommRing L] [CommRing B] [CommRing R]
    [IsNoetherianRing R] (a : L) (φ : NodeAlgebra L a →+* B)
    [Etale (Spec.map (CommRingCat.ofHom φ))] (ρ : B →+* R)
    (zero : ∀ i, ρ (φ (coord a i)) = 0)
    (u : Spec (.of R) ⟶ Spec (.of L)) [Etale u]
    (hu : u = Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom φ) ≫
      Spec.algebraMap L (NodeAlgebra L a)) :
    ∃ (T : Type) (_ : CommRing T) (_ : IsNoetherianRing T)
      (_ : Algebra (NodeAlgebra R 0) T) (_ : Algebra.Etale (NodeAlgebra R 0) T)
      (_ : Algebra R T) (_ : IsScalarTower R (NodeAlgebra R 0) T)
      (τ : T →ₐ[R] R) (k : Spec (.of T) ⟶ Spec (.of B)),
      Etale k ∧ τ.comp (IsScalarTower.toAlgHom R (NodeAlgebra R 0) T) = origin R ∧
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ k = Spec.map (CommRingCat.ofHom ρ) ∧
      k ≫ Spec.map (CommRingCat.ofHom φ) ≫ Spec.algebraMap L (NodeAlgebra L a) =
        Spec.algebraMap (NodeAlgebra R 0) T ≫ Spec.algebraMap R (NodeAlgebra R 0) ≫ u := by
  let v := ρ.comp (φ.comp (algebraMap L (NodeAlgebra L a)))
  have va : v a = 0 := by
    change ρ (φ (algebraMap L (NodeAlgebra L a) a)) = 0
    rw [← coord_zero_mul_coord_one,map_mul,map_mul,zero,zero,mul_zero]
  have uv : u = Spec.map (CommRingCat.ofHom v) := by
    rw [hu]
    unfold Spec.algebraMap
    rw [← Spec.map_comp,← Spec.map_comp]
    rfl
  let i := CommRingCat.ofHom φ
  let j := CommRingCat.ofHom (mapRingHom v va)
  let P := pushout i j
  let p := pushout.inl i j
  let q := pushout.inr i j
  have pb := bigJFixed_split_extension v va
  have : Etale (Spec.map (CommRingCat.ofHom v)) := by rw [← uv]; infer_instance
  have : Etale (Spec.map j) := MorphismProperty.of_isPullback (P := @Etale) pb.flip inferInstance
  have sq := isPullback_SpecMap_pushout i j
  have ep : Etale (Spec.map p) := MorphismProperty.of_isPullback (P := @Etale) sq.flip inferInstance
  have eq : Etale (Spec.map q) := MorphismProperty.of_isPullback (P := @Etale) sq inferInstance
  have c : i ≫ CommRingCat.ofHom ρ = j ≫ CommRingCat.ofHom (origin R).toRingHom := by
    apply CommRingCat.hom_ext
    apply NodeAlgebra.ringHom_ext
    · intro l
      change v l = origin R (mapRingHom v va (algebraMap L (NodeAlgebra L a) l))
      rw [mapRingHom_algebraMap,AlgHom.commutes]
      rfl
    · change ρ (φ (coord a 0)) = origin R (mapRingHom v va (coord a 0))
      rw [zero,mapRingHom_coord,origin_coord]
    · change ρ (φ (coord a 1)) = origin R (mapRingHom v va (coord a 1))
      rw [zero,mapRingHom_coord,origin_coord]
  let d := pushout.desc _ _ c
  have pd : p ≫ d = CommRingCat.ofHom ρ := pushout.inl_desc ..
  have qd : q ≫ d = CommRingCat.ofHom (origin R).toRingHom := pushout.inr_desc ..
  let : Algebra (NodeAlgebra R 0) P := q.hom.toAlgebra
  let : Algebra R P := (q.hom.comp (algebraMap R (NodeAlgebra R 0))).toAlgebra
  have tower : IsScalarTower R (NodeAlgebra R 0) P := IsScalarTower.of_algebraMap_eq' rfl
  have et : Algebra.Etale (NodeAlgebra R 0) P :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp eq)
  have : IsNoetherianRing (NodeAlgebra R 0) := Algebra.FiniteType.isNoetherianRing R _
  have noeth : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing (NodeAlgebra R 0) _
  let τ : P →ₐ[R] R := { d.hom with
    commutes' := fun z => (ConcreteCategory.congr_hom qd (algebraMap R (NodeAlgebra R 0) z)).trans
      ((origin R).commutes z) }
  refine ⟨P,_,noeth,_,et,_,tower,τ,Spec.map p,ep,?_,?_,?_⟩
  · exact AlgHom.toRingHom_injective (congrArg CommRingCat.Hom.hom qd)
  · change Spec.map d ≫ Spec.map p = _
    rw [← Spec.map_comp,pd]
  · change Spec.map p ≫ Spec.map i ≫ _ = Spec.map q ≫ _ ≫ u
    rw [uv,← Category.assoc,sq.w,Category.assoc,pb.w]

end HodgeAtoms
