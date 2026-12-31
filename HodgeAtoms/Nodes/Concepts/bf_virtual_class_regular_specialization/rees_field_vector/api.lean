module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_vector
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_field
import StacksFrontier.AlgebraicGeometry.Spaces.ThickeningAffineOverAffineBase.QuotientPushout
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.ImmersionBounded

public section
open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped AlgebraicGeometry TensorProduct
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees

/-- Lift a field point with prescribed values on every new normal coordinate. -/
theorem regularSpecialization_reesFieldVector {T X W Y A Z : Scheme.{0}}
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
      ∀ d : σ → F, ∃ w : doubleExtRees K L →+* F, w.comp φ = t ∧ w.comp (algebraMap _ _) = y ∧
        ∀ j, ∃ z : doubleExtRees K L,
          z.val = AddMonoidAlgebra.single (0, 1) (f.appTop (AffineSpace.coord Y j)) ∧ w z = d j := by
  have flatLift {R S : Type} [CommRing R] [CommRing S]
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
  have zeroRing {T Y A W : Scheme.{0}} [IsAffine Y] [IsAffine A]
      (i : T ⟶ Y) [IsClosedImmersion i] {σ : Type}
      (f : A ⟶ 𝔸(σ; Y)) [Etale f] (k : W ⟶ A) (r : W ⟶ T)
      (sq : IsPullback k r f (AffineSpace.homOfVector i (fun _ : σ => 0))) :
      let M := MvPolynomial σ Γ(Y, ⊤)
      ∃ ψ : M →+* Γ(A, ⊤), Smooth (Spec.map (CommRingCat.ofHom ψ)) ∧
        ψ.comp C = (f ≫ 𝔸(σ; Y) ↘ Y).appTop.hom ∧
        ((RingHom.ker i.appTop.hom).map C ⊔ Ideal.span (Set.range (MvPolynomial.X : σ → M))).map ψ =
          RingHom.ker k.appTop.hom ∧
        ∀ j, ψ (MvPolynomial.X j) = f.appTop (AffineSpace.coord Y j) := by
    intro M
    let e := AffineSpace.isoOfIsAffine σ Y
    let π := 𝔸(σ; Y) ↘ Y
    let o := AffineSpace.homOfVector i (fun _ : σ => 0)
    let θ := (Scheme.ΓSpecIso (.of M)).inv ≫ e.hom.appTop
    have : IsIso e.hom.appTop := Stacks.AlgebraicGeometry.isIso_appTop _
    have : IsIso θ := by unfold θ; infer_instance
    refine ⟨f.appTop.hom.comp θ.hom, ?_, ?_, ?_, ?_⟩
    · have hf : Spec.map f.appTop = A.isoSpec.inv ≫ f ≫ (𝔸(σ; Y)).isoSpec.hom := by
        rw [← Scheme.isoSpec_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
      change Smooth (Spec.map (θ ≫ f.appTop))
      rw [Spec.map_comp, hf]
      infer_instance
    · have ht : θ.hom = eval₂Hom π.appTop.hom (AffineSpace.coord Y) := by
        unfold θ e
        rw [AffineSpace.isoOfIsAffine_hom_appTop, Iso.inv_hom_id_assoc]
        rfl
      rw [ht, Scheme.Hom.comp_appTop, CommRingCat.hom_comp]
      ext a
      exact congrArg f.appTop.hom (MvPolynomial.eval₂Hom_C π.appTop.hom (AffineSpace.coord Y) a)
    · have : IsAffine T := isAffine_of_isAffineHom i
      have : IsClosedImmersion (o ≫ π) := by
        rw [show o ≫ π = i from AffineSpace.homOfVector_over _ _]
        infer_instance
      have : IsClosedImmersion o := IsClosedImmersion.of_comp o π
      have hs : Function.Surjective θ.hom := ((ConcreteCategory.isIso_iff_bijective θ).mp ‹IsIso θ›).2
      have h := (regularSpecialization_zeroIdeal i σ).2
      rw [Scheme.Hom.comp_appTop, ← Category.assoc] at h
      rw [Stacks.AlgebraicGeometry.ker_appTop_of_isPullback_isClosedImmersion sq, ← h, ← Ideal.map_map]
      exact congrArg (Ideal.map f.appTop.hom) (Ideal.map_comap_of_surjective θ.hom hs (RingHom.ker o.appTop.hom))

    · intro j
      have ht : θ.hom = eval₂Hom π.appTop.hom (AffineSpace.coord Y) := by
        unfold θ e
        rw [AffineSpace.isoOfIsAffine_hom_appTop, Iso.inv_hom_id_assoc]
        rfl
      rw [RingHom.comp_apply, ht]
      exact congrArg f.appTop.hom (MvPolynomial.eval₂Hom_X' π.appTop.hom (AffineSpace.coord Y) j)
  intro φ hφ F _ t y ht hv hy d
  obtain ⟨ψ, sm, hc, hi, hcoord⟩ := zeroRing n f k r sq
  let P := I.map b.appTop.hom
  let Q := RingHom.ker n.appTop.hom
  let D := Q.map C ⊔ Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ Γ(Y, ⊤)))
  let a := y.comp (ψ.comp C)
  have ha : t.comp (algebraMap _ _) = a.comp b.appTop.hom := by
    rw [ht, e, ← hc]; rfl
  obtain ⟨t₁, ht₁, et₁⟩ := flatLift b.appTop.hom hb I J P Q rfl
    (Stacks.AlgebraicGeometry.ker_appTop_of_isPullback_isClosedImmersion hn).symm t a ha
  have hswap_coeff : ∀ {S : Type} [CommRing S] (P Q : Ideal S) (x : doubleExtRees P Q)
      (p : ℤ × ℤ),
      ((swap P Q x : doubleExtRees Q P) : AddMonoidAlgebra S (ℤ × ℤ)).coeff p =
        ((x : doubleExtRees P Q) : AddMonoidAlgebra S (ℤ × ℤ)).coeff (p.2, p.1) := by
    intro S _ P Q x p
    have hdecomp : x = ∑ q ∈ ((x : AddMonoidAlgebra S (ℤ × ℤ))).coeff.support,
        mono P Q q (((x : AddMonoidAlgebra S (ℤ × ℤ))).coeff q) (coeff_mem P Q x q) := by
      apply Subtype.ext
      have hsum := (AddMonoidAlgebra.sum_coeff_single
        ((x : doubleExtRees P Q) : AddMonoidAlgebra S (ℤ × ℤ))).symm
      simpa [Finsupp.sum] using hsum
    have hswapx : swap P Q x =
        ∑ q ∈ ((x : AddMonoidAlgebra S (ℤ × ℤ))).coeff.support,
          mono Q P (q.2, q.1) (((x : AddMonoidAlgebra S (ℤ × ℤ))).coeff q)
            (by simp [Ideal.mul_comm]) := by
      conv_lhs => rw [hdecomp]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro q _
      exact swap_mono P Q q _ _
    rw [hswapx]
    have hval : ∀ (s : Finset (ℤ × ℤ)) (g : (ℤ × ℤ) → doubleExtRees Q P),
        ((∑ q ∈ s, g q : doubleExtRees Q P) : AddMonoidAlgebra S (ℤ × ℤ)) =
          ∑ q ∈ s, ((g q : doubleExtRees Q P) : AddMonoidAlgebra S (ℤ × ℤ)) := by
      intro s g
      simp
    rw [hval, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
    simp only [mono_val, AddMonoidAlgebra.coeff_single]
    by_cases hp : (p.2, p.1) ∈ ((x : AddMonoidAlgebra S (ℤ × ℤ))).coeff.support
    · rw [Finset.sum_eq_single (p.2, p.1)]
      · simp
      · intro q _ hqne
        apply Finsupp.single_eq_of_ne'
        intro h
        exact hqne (Prod.ext_iff.mpr ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩)
      · intro hmem
        exact absurd hp hmem
    · have hcoeff0 : ((x : AddMonoidAlgebra S (ℤ × ℤ))).coeff (p.2, p.1) = 0 :=
        Finsupp.notMem_support_iff.mp hp
      rw [hcoeff0]
      apply Finset.sum_eq_zero
      intro q hq
      apply Finsupp.single_eq_of_ne'
      intro h
      apply hp
      have hqeq : q = (p.2, p.1) :=
        Prod.ext_iff.mpr ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩
      rw [← hqeq]
      exact hq
  have sw : ∀ {S : Type} [CommRing S] (P Q : Ideal S) (x : doubleExtRees P Q)
      (p : ℤ × ℤ), (swap P Q x).val.coeff p = x.val.coeff (p.2, p.1) := by
    intro S _ P Q x p
    exact hswap_coeff P Q x p
  let t₀ := t₁.comp (swap P Q).symm.toRingEquiv.toRingHom
  obtain ⟨u₂, hu₂, hs⟩ := regularSpecialization_reesVector Q P t₀ σ d
  let t₂ := u₂.comp (swap (P.map C) D).toRingEquiv.toRingHom
  have et₂ (x : doubleExtRees P Q) (z : doubleExtRees (P.map C) D)
      (hz : ∀ l, z.val.coeff l = C (x.val.coeff l)) : t₂ z = t₁ x := by
    refine (hu₂ (swap P Q x) (swap (P.map C) D z) ?_).trans ?_
    · intro l
      rw [sw, sw, hz]
    · exact congrArg t₁ ((swap P Q).symm_apply_apply x)
  have hv₂ : t₂ (v (P.map C) D) = 0 := by
    refine (et₂ (v P Q) _ ?_).trans ((et₁ (v I J) _ ?_).trans hv)
    all_goals intro l; by_cases h : (0, -1) = l <;> simp [AddMonoidAlgebra.coeff_single, h]
  have symb (j : σ) : ∃ z : doubleExtRees (P.map C) D,
      z.val = AddMonoidAlgebra.single (0, 1) (MvPolynomial.X j) ∧ t₂ z = d j := by
    obtain ⟨b', hb', hval⟩ := hs j
    let z := (swap (P.map C) D).symm b'
    have ez : swap (P.map C) D z = b' := AlgEquiv.apply_symm_apply _ _
    refine ⟨z, ?_, (congrArg u₂ ez).trans hval⟩
    ext l : 2
    have h := sw (P.map C) D z (l.2, l.1)
    rw [ez, hb'] at h
    refine h.symm.trans ?_
    simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.ext_iff, and_comm]
  have hψ : t₂.comp (algebraMap _ _) = y.comp ψ := by
    apply MvPolynomial.ringHom_ext
    · intro x
      refine (et₂ (algebraMap _ _ x) _ ?_).trans (DFunLike.congr_fun ht₁ x)
      intro l
      change (AddMonoidAlgebra.single 0 (C x) : AddMonoidAlgebra _ (ℤ × ℤ)).coeff l =
        C ((AddMonoidAlgebra.single 0 x : AddMonoidAlgebra _ (ℤ × ℤ)).coeff l)
      by_cases h : (0 : ℤ × ℤ) = l <;> simp [AddMonoidAlgebra.coeff_single, h]
    · intro j
      have hx : ψ (MvPolynomial.X j) ∈ L := by
        rw [show L = D.map ψ from hi.symm]
        exact Ideal.mem_map_of_mem ψ (show MvPolynomial.X j ∈ D from
          (show Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ Γ(Y, ⊤))) ≤ D from le_sup_right) (Ideal.subset_span (Set.mem_range_self j)))
      have hz : y (ψ (MvPolynomial.X j)) = 0 := hy hx
      obtain ⟨z, ez, _⟩ := symb j
      have eq : algebraMap (MvPolynomial σ Γ(Y, ⊤)) (doubleExtRees (P.map C) D) (MvPolynomial.X j) =
          v (P.map C) D * z := by
        apply Subtype.ext
        rw [Subalgebra.coe_mul, v_val]
        change (AddMonoidAlgebra.single 0 (MvPolynomial.X j) : AddMonoidAlgebra (MvPolynomial σ Γ(Y, ⊤)) (ℤ × ℤ)) =
          AddMonoidAlgebra.single (0, -1) 1 * z.val
        rw [ez, AddMonoidAlgebra.single_mul_single, one_mul]
        rfl
      rw [RingHom.comp_apply, eq, map_mul, hv₂, zero_mul]
      exact hz.symm
  have he : (P.map C).map ψ = I.map p.appTop.hom := by
    rw [Ideal.map_map, hc, e, ← Ideal.map_map]
  obtain ⟨w, hw, ew⟩ := flatLift ψ sm (P.map C) D _ L he hi
    t₂ y hψ
  refine ⟨w, ?_, hw, ?_⟩
  swap
  ·
    intro j
    obtain ⟨z, ez, dz⟩ := symb j
    obtain ⟨u, _, hu⟩ := regularSpecialization_reesTransport ψ sm (P.map C) D _ L he hi
    refine ⟨u z, ?_, (ew z _ (hu z)).trans dz⟩
    ext l
    rw [hu, ez, ← hcoord]
    by_cases h : (0, 1) = l <;> simp [AddMonoidAlgebra.coeff_single, h]
  apply RingHom.ext
  intro x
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
  · rw [et₂ (g x) z hz]
    exact et₁ x (g x) (eg x)

end HodgeAtoms.Stack
