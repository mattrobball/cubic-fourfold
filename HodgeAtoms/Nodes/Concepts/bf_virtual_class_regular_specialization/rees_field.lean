module

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_eval
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_morphism
import StacksFrontier.AlgebraicGeometry.Spaces.ThickeningAffineOverAffineBase.QuotientPushout

public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- Extend a compatible pair of points to the flat base change of a double deformation. -/
private theorem regularSpecialization_reesFlatField {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (sm : Smooth (Spec.map (CommRingCat.ofHom f)))
    (I J : Ideal R) (K L : Ideal S) (hi : I.map f = K) (hj : J.map f = L)
    {F : Type} [Field F] (t : doubleExtRees I J →+* F) (y : S →+* F)
    (ht : t.comp (algebraMap R _) = y.comp f) :
    ∃ w : doubleExtRees K L →+* F, w.comp (algebraMap S _) = y ∧
      ∀ (x : doubleExtRees I J) (z : doubleExtRees K L),
        (∀ d, z.val.coeff d = f (x.val.coeff d)) → w z = t x := by
  subst K L
  let _ := f.toAlgebra
  let _ := y.toAlgebra
  let _ := (y.comp f).toAlgebra
  have : IsScalarTower R S F := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Flat R S := RingHom.flat_algebraMap_iff.mp
    (Flat.SpecMap_iff.mp (inferInstance : Flat (Spec.map (CommRingCat.ofHom f))))
  obtain ⟨e, he⟩ := doubleExtRees_flatBaseChange (S := S) I J
  let a : doubleExtRees I J →ₐ[R] F := { t with commutes' := DFunLike.congr_fun ht }
  let w := ((AlgHom.liftEquiv R S _ F) a).comp e.symm.toAlgHom
  refine ⟨w.toRingHom, RingHom.ext w.commutes, ?_⟩
  intro x z hz
  have eq : z = e (1 ⊗ₜ[R] x) := by
    apply Subtype.ext
    ext d
    exact (hz d).trans ((he 1 x d).trans (one_mul _)).symm
  rw [eq]
  change ((AlgHom.liftEquiv R S _ F) a) (e.symm (e _)) = a x
  rw [AlgEquiv.symm_apply_apply, AlgHom.liftEquiv_tmul, one_smul]

open MvPolynomial

/-- A point over the centre extends along the two étale chart changes
and the intervening polynomial stabilization. -/
theorem regularSpecialization_reesField {T X W Y A Z : Scheme.{0}}
    [IsAffine X] [IsAffine Y] [IsAffine A] (i : T ⟶ X) [IsClosedImmersion i]
    (b : Y ⟶ X) [Etale b] (n : W ⟶ Y) (q : W ⟶ T) (hn : IsPullback n q b i)
    {σ : Type} [Finite σ] (f : A ⟶ 𝔸(σ; Y)) [Etale f] (k : Z ⟶ A) (r : Z ⟶ W)
    (sq : IsPullback k r f (AffineSpace.homOfVector n (fun _ : σ => 0)))
    (p : A ⟶ X) (hp : p = f ≫ (𝔸(σ; Y) ↘ Y) ≫ b)
    (I : Ideal Γ(X, ⊤)) (K : Ideal Γ(A, ⊤)) (hK : I.map p.appTop.hom = K) :
    let J := RingHom.ker i.appTop.hom
    let L := RingHom.ker k.appTop.hom
    ∀ (φ : doubleExtRees I J →+* doubleExtRees K L)
      (_ : ∀ x d, (φ x).val.coeff d = p.appTop (x.val.coeff d))
      {F : Type} [Field F] (t : doubleExtRees I J →+* F) (y : Γ(A, ⊤) →+* F),
      t.comp (algebraMap _ _) = y.comp p.appTop.hom → t (v I J) = 0 → L ≤ RingHom.ker y →
      ∃ w : doubleExtRees K L →+* F, w.comp φ = t ∧ w.comp (algebraMap _ _) = y := by
  subst K
  intro J L
  have : IsAffine T := isAffine_of_isAffineHom i
  have : IsClosedImmersion n := MorphismProperty.of_isPullback hn.flip inferInstance
  have hb : Smooth (Spec.map b.appTop) := by
    rw [show Spec.map b.appTop = Y.isoSpec.inv ≫ b ≫ X.isoSpec.hom by
      rw [← Scheme.isoSpec_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]]
    infer_instance
  obtain ⟨g, hg, eg⟩ := regularSpecialization_reesTransport b.appTop.hom hb I J
    (I.map b.appTop.hom) (RingHom.ker n.appTop.hom) rfl
    (Stacks.AlgebraicGeometry.ker_appTop_of_isPullback_isClosedImmersion hn).symm
  have e : p.appTop.hom = (f ≫ 𝔸(σ; Y) ↘ Y).appTop.hom.comp b.appTop.hom := by
    rw [hp, ← Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
  intro φ hφ F _ t y ht _ hy
  obtain ⟨ψ, sm, hc, hi⟩ := regularSpecialization_zeroRing n f k r sq
  let P := I.map b.appTop.hom
  let Q := RingHom.ker n.appTop.hom
  let D := Q.map C ⊔ Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ Γ(Y, ⊤)))
  let a := y.comp (ψ.comp C)
  have ha : t.comp (algebraMap _ _) = a.comp b.appTop.hom := by
    rw [ht, e, ← hc]; rfl
  obtain ⟨t₁, ht₁, et₁⟩ := regularSpecialization_reesFlatField b.appTop.hom hb I J P Q rfl
    (Stacks.AlgebraicGeometry.ker_appTop_of_isPullback_isClosedImmersion hn).symm t a ha
  let δ := eval (fun _ : σ => (0 : Γ(Y, ⊤)))
  have hδ : δ.comp C = RingHom.id _ := by ext; simp [δ]
  have hd : D.map δ ≤ Q := by
    unfold D
    rw [Ideal.map_sup, Ideal.map_map, hδ, Ideal.map_id]
    refine sup_le le_rfl (Ideal.map_le_iff_le_comap.mpr (Ideal.span_le.mpr ?_))
    rintro _ ⟨j, rfl⟩
    change δ (MvPolynomial.X j) ∈ Q
    simp [δ]
  obtain ⟨ρ, hρ, eρ⟩ := regularSpecialization_reesEval P Q (P.map C) D C δ hδ
    (by rw [Ideal.map_map, hδ, Ideal.map_id]) hd
  have hψ : a.comp δ = y.comp ψ := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [a, δ]
    · intro j
      have hx : ψ (MvPolynomial.X j) ∈ L := by
        rw [show L = D.map ψ from hi.symm]
        exact Ideal.mem_map_of_mem ψ (show MvPolynomial.X j ∈ D from
          (show Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ Γ(Y, ⊤))) ≤ D from le_sup_right) (Ideal.subset_span (Set.mem_range_self j)))
      have hz : y (ψ (MvPolynomial.X j)) = 0 := hy hx
      simp [δ, hz]
  have he : (P.map C).map ψ = I.map p.appTop.hom := by
    rw [Ideal.map_map, hc, e, ← Ideal.map_map]
  obtain ⟨w, hw, ew⟩ := regularSpecialization_reesFlatField ψ sm (P.map C) D _ L he hi
    (t₁.comp ρ) y (by rw [RingHom.comp_assoc, hρ, ← RingHom.comp_assoc, ht₁, hψ])
  refine ⟨w, RingHom.ext fun x => ?_, hw⟩
  let m := AddMonoidAlgebra.mapRingHom (ℤ × ℤ) (C : Γ(Y, ⊤) →+* MvPolynomial σ Γ(Y, ⊤))
  have hm : m (g x).val ∈ doubleExtRees (P.map C) D := by
    rw [mem_iff]
    intro d
    unfold m
    rw [AddMonoidAlgebra.coeff_mapRingHom]
    have h := Ideal.mem_map_of_mem (C : Γ(Y, ⊤) →+* MvPolynomial σ Γ(Y, ⊤))
      (coeff_mem P Q (g x) d)
    rw [Ideal.map_mul, Ideal.map_pow, Ideal.map_pow] at h
    exact (mul_le_mul' le_rfl (Ideal.pow_right_mono (show Q.map C ≤ D from le_sup_left) _)) h
  let z : doubleExtRees (P.map C) D := ⟨_, hm⟩
  have hz (d) : z.val.coeff d = C ((g x).val.coeff d) :=
    AddMonoidAlgebra.coeff_mapRingHom _ _ _
  refine (ew z (φ x) ?_).trans ?_
  · intro d
    rw [hφ, hz, eg]
    exact DFunLike.congr_fun (e.trans (congrArg (fun u => RingHom.comp u b.appTop.hom) hc.symm)) _
  · rw [RingHom.comp_apply, eρ (g x) z hz]
    exact et₁ x (g x) (eg x)

end HodgeAtoms.Stack
