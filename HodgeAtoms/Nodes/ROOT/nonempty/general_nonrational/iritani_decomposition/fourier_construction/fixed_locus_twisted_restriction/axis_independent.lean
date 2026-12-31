module
public import TauCeti.RingTheory.Node.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale

public section
open CategoryTheory AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry TauCeti.NodeAlgebra
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Two independent relative tests at a node cannot belong to the same
axis. A nonconstant first test on one axis has nonzero derivative there. -/
theorem bigJFixed_axis_independent {K R : Type} [Field K] [CommRing R] (a : R)
    {P : Scheme.{0}} (χ : P ⟶ Spec (.of (NodeAlgebra R a))) [Etale χ]
    (v u : Spec (.of (TrivSqZeroExt K K)) ⟶ P)
    (d e : NodeAlgebra R a →+* TrivSqZeroExt K K)
    (hd : Spec.map (CommRingCat.ofHom d) = v ≫ χ)
    (he : Spec.map (CommRingCat.ofHom e) = u ≫ χ)
    (γ : R →+* K)
    (bd : ∀ z, d (algebraMap R (NodeAlgebra R a) z) = TrivSqZeroExt.inl (γ z))
    (be : ∀ z, e (algebraMap R (NodeAlgebra R a) z) = TrivSqZeroExt.inl (γ z))
    (l m : Fin 2) (lm : l ≠ m) (dl : d (coord a l) = 0) :
    let i := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)
    let j := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom K K))
    i ≫ v = i ≫ u → j ≫ i ≫ v ≠ v →
    (∀ c : Spec (.of (TrivSqZeroExt K K)) ⟶ Spec (.of (TrivSqZeroExt K K)), c ≫ v ≠ u) →
    (d (coord a m)).snd ≠ 0 ∧ e (coord a l) ≠ 0 := by
  intro i j same non indep
  have : IsFirstOrderThickening i := IsFirstOrderThickening.SpecMap_fstHom (R := K) (M := K)
  have unique (b v : Spec (.of (TrivSqZeroExt K K)) ⟶ P) (base : i ≫ b = i ≫ v)
      (eq : b ≫ χ = v ≫ χ) : b = v := by
    obtain ⟨_,_,un⟩ := FormallyEtale.existsUnique_lift (f := χ) i (i ≫ v) (v ≫ χ) (Category.assoc _ _ _)
    exact (un b ⟨base,eq⟩).trans (un v ⟨rfl,rfl⟩).symm
  have nz : (d (coord a m)).snd ≠ 0 := by
    intro hm
    let r := (TrivSqZeroExt.inlHom K K).comp (TrivSqZeroExt.fstHom K K K).toRingHom
    have hd' : r.comp d = d := by
      have hc (b) : r (d (coord a b)) = d (coord a b) := by
        apply TrivSqZeroExt.ext
        · rfl
        · change 0 = _
          rcases (show b = l ∨ b = m by omega) with rfl | rfl
          · rw [dl]; rfl
          · exact hm.symm
      exact NodeAlgebra.ringHom_ext (fun z => by rw [RingHom.comp_apply,bd]; rfl) (hc 0) (hc 1)
    apply non
    apply unique
    · have ij : i ≫ j = 𝟙 _ := by
        unfold i j
        rw [← Spec.map_comp,← Spec.map_id]
        rfl
      rw [← Category.assoc,ij,Category.id_comp]
    · rw [Category.assoc,Category.assoc,← hd]
      unfold i j
      rw [← Spec.map_comp,← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext hd')
  refine ⟨nz,?_⟩
  intro el
  let b := (e (coord a m)).snd / (d (coord a m)).snd
  let r := (TrivSqZeroExt.map (b • (LinearMap.id : K →ₗ[K] K))).toRingHom
  let c := Spec.map (CommRingCat.ofHom r)
  have fst : ∀ z, (d z).fst = (e z).fst := by
    have eq : CommRingCat.ofHom d ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom =
        CommRingCat.ofHom e ≫ CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom := by
      apply Spec.map_injective
      rw [Spec.map_comp,Spec.map_comp,hd,he,← Category.assoc,← Category.assoc,same]
    exact fun z => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) z
  have re : r.comp d = e := by
    have hc (t) : r (d (coord a t)) = e (coord a t) := by
      rcases (show t = l ∨ t = m by omega) with rfl | rfl
      · rw [dl,el,map_zero]
      apply TrivSqZeroExt.ext
      · exact (TrivSqZeroExt.fst_map _ _).trans (fst _)
      · rw [show r (d (coord a t)) = TrivSqZeroExt.map (b • (LinearMap.id : K →ₗ[K] K)) _ from rfl,
          TrivSqZeroExt.snd_map]
        exact div_mul_cancel₀ _ nz
    exact NodeAlgebra.ringHom_ext (fun z => by
      rw [RingHom.comp_apply,bd,be]
      exact TrivSqZeroExt.map_inl _ _) (hc 0) (hc 1)
  have ci : i ≫ c = i := by
    unfold i c
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (TrivSqZeroExt.fst_map _)))
  have eq : c ≫ v ≫ χ = u ≫ χ := by
    rw [← hd,← he]
    unfold c
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext re)
  apply indep c
  exact unique _ _ (by rw [← Category.assoc,ci,same]) (by rw [Category.assoc,eq])

end HodgeAtoms
