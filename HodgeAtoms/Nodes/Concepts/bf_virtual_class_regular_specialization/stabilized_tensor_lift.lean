module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.product_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_stabilized_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_induces

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct Classical Pseudofunctor.StrongTrans AlgebraicGeometry
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
/-- Lift a stabilized point on the double special fibre through a common smooth
chart with prescribed tensor point on the second chart. -/
theorem regularSpecialization_stabilizedLift {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} {c d e : RelativeConeEmbeddingChart p}
    [IsAffine c.P] [IsAffine d.P] (a : RelativeConeAmbientComparisonData c e)
    (b : RelativeConeAmbientComparisonData d e) {K : Type} [Field K]
    (hS : IsAlgebraicStack S) (atlas : SmoothAtlas S.toSchPseudofunctor)
    [IsAffine d.U] (Ω : d.U.Modules) [Ω.IsQuasicoherent]
    (δ : (@Scheme.Hom.conormal _ _ d.i (@IsImmersion.instOfIsClosedImmersion _ _ _ d.isClosedImmersion)).obj ⟶ Ω)
    (hd : IsChartCotangentDifferential hS atlas d Ω δ)
    (chart : StackInGroupoids.Hom (schemeStack e.P) (twoFibreProductStack d.toTarget c.toTarget))
    (het : IsRepresentableWith (HoldsViaSome @Etale) chart)
    (er : chart ≫ TauCeti.Stack.twoFiberProduct.fst d.toTarget c.toTarget ≅ schemeStackMap b.ambientMap)
    (es : chart ≫ TauCeti.Stack.twoFiberProduct.snd d.toTarget c.toTarget ≅ schemeStackMap a.ambientMap)
    (π : e.P ⟶ Spec (.of K)) [Smooth π] (z : e.U) :
    letI := d.isClosedImmersion
    ∃ (H : Scheme.{0}) (_ : IsAffine H) (_ : AlgebraicGeometry.IsIntegral H)
      (h : H ⟶ e.P), Etale h ∧ e.i z ∈ Set.range h ∧
      ∀ (I : Ideal Γ(c.P, ⊤)) (J : Ideal Γ(d.P, ⊤)) (M : Ideal Γ(H, ⊤)),
        let f := h ≫ a.ambientMap
        let g := h ≫ b.ambientMap
        let C := RingHom.ker c.i.appTop.hom
        let D := RingHom.ker d.i.appTop.hom
        let L := RingHom.ker (pullback.fst h e.i).appTop.hom
        I.map f.appTop.hom = M → J.map g.appTop.hom = M →
        ∃ (φ : doubleExtRees I C →+* doubleExtRees M L)
          (ψ : doubleExtRees J D →+* doubleExtRees M L),
          Smooth (Spec.map (CommRingCat.ofHom φ)) ∧ Smooth (Spec.map (CommRingCat.ofHom ψ)) ∧
          φ (u I C) = ψ (u J D) ∧ φ (v I C) = ψ (v J D) ∧
          (∀ (x : doubleExtRees I C) (t : ℤ × ℤ), (φ x).val.coeff t = f.appTop (x.val.coeff t)) ∧
          (∀ (x : doubleExtRees J D) (t : ℤ × ℤ), (ψ x).val.coeff t = g.appTop (x.val.coeff t)) ∧
          ∀ {σ τ : Type} [Finite σ] [Finite τ]
            (A B : Ideal (MvPolynomial σ Γ(c.P, ⊤))) (E G : Ideal (MvPolynomial τ Γ(d.P, ⊤))),
            I.map MvPolynomial.C = A →
            C.map MvPolynomial.C ⊔ Ideal.span (Set.range MvPolynomial.X) = B →
            J.map MvPolynomial.C = E →
            D.map MvPolynomial.C ⊔ Ideal.span (Set.range MvPolynomial.X) = G →
            ∀ (k : Spec (.of (doubleExtRees A B)) ⟶ Spec (.of K)) [LocallyOfFiniteType k],
            ∃ (α : doubleExtRees I C →+* doubleExtRees A B)
              (β : doubleExtRees J D →+* doubleExtRees E G)
              (P : CommRingCat.{0}) (_ : IsDomain P) (q : Spec P ⟶ Spec (.of K))
              (_ : LocallyOfFiniteType q) (r : CommRingCat.of (doubleExtRees A B) ⟶ P)
              (s' : CommRingCat.of (doubleExtRees E G) ⟶ P),
              (∀ x d, (α x).val.coeff d = MvPolynomial.C (x.val.coeff d)) ∧
              (∀ x d, (β x).val.coeff d = MvPolynomial.C (x.val.coeff d)) ∧
              Smooth (Spec.map r) ∧ Smooth (Spec.map s') ∧
              r (u A B) = s' (u E G) ∧ r (v A B) = s' (v E G) ∧
              ∀ {F : Type} [Field F] {T : Scheme.{0}} (y : T ⟶ H) (l : T ⟶ e.U)
                (_ : y ≫ h = l ≫ e.i) (ν : Γ(T, ⊤) →+* F)
                (x₁ : doubleExtRees A B →+* F)
                (y₂ : (E.AssociatedGraded ⊗[MvPolynomial τ Γ(d.P, ⊤)] G.AssociatedGraded) →+* F),
                let t := x₁.comp α
                let s₁ := fun r : Γ(d.P, ⊤) =>
                  if hr : MvPolynomial.C r ∈ E ^ 1 then
                    y₂ (Ideal.AssociatedGraded.mk E 1 ⟨MvPolynomial.C r, hr⟩ ⊗ₜ[MvPolynomial τ Γ(d.P, ⊤)]
                      (1 : G.AssociatedGraded)) else 0
                let s₂ := fun r : Γ(d.P, ⊤) =>
                  if hr : MvPolynomial.C r ∈ G ^ 1 then
                    y₂ ((1 : E.AssociatedGraded) ⊗ₜ[MvPolynomial τ Γ(d.P, ⊤)]
                      Ideal.AssociatedGraded.mk G 1 ⟨MvPolynomial.C r, hr⟩) else 0
                let Y := ν.comp y.appTop.hom
                t.comp (algebraMap _ _) = Y.comp f.appTop.hom →
                (∀ r, y₂ (algebraMap (MvPolynomial τ Γ(d.P, ⊤)) E.AssociatedGraded (MvPolynomial.C r)
                  ⊗ₜ[MvPolynomial τ Γ(d.P, ⊤)] (1 : G.AssociatedGraded)) = Y (g.appTop r)) →
                t (u I C) = 0 → t (v I C) = 0 →
                (∀ x : doubleExtRees M L →+* F, x.comp φ = t → x.comp (algebraMap _ _) = Y →
                  (∀ r ∈ J, ∀ w : doubleExtRees J D,
                    w.val = AddMonoidAlgebra.single (1, 0) r → x (ψ w) = s₁ r) ∧
                  ∃ τ : Γ(Ω, ⊤) →ₛₗ[(l ≫ b.chartMap).appTop.hom] Γ(T, ⊤),
                    ∀ r : Γ(d.i.ker.sheaf, ⊤), ∀ w : doubleExtRees J D,
                      w.val = AddMonoidAlgebra.single (0, 1) (show Γ(d.P, ⊤) from d.i.ker.sheafι.app ⊤ r) →
                      s₂ (show Γ(d.P, ⊤) from d.i.ker.sheafι.app ⊤ r) - x (ψ w) = ν (τ (Scheme.Modules.Hom.app δ ⊤
                        (Scheme.Modules.Hom.app d.i.conormalObjIsoPullbackKer.inv ⊤
                          (d.i.pullbackSections d.i.ker.sheaf ⊤ r))))) →
                ∃ w : P →+* F, w.comp r.hom = x₁ ∧
                  (w.comp s'.hom) (u E G) = 0 ∧ (w.comp s'.hom) (v E G) = 0 ∧
                  ∃ p : (doubleExtRees E G ⧸ Ideal.span {u E G, v E G}) →+* F,
                    p.comp (Ideal.Quotient.mk _) = w.comp s'.hom ∧
                    p.comp (tensorToQuot E G).toRingHom = y₂ := by
  have := d.isClosedImmersion
  obtain ⟨H, hH, hI, h, hh, hz, data⟩ :=
    regularSpecialization_productLift a b hS atlas Ω δ hd chart het er es π z
  refine ⟨H, hH, hI, h, hh, hz, ?_⟩
  intro I J M f g C D L hf hg
  obtain ⟨φ, ψ, sm, sn, hu, hv, hφ, hψ, lift⟩ := data I J M hf hg
  refine ⟨φ, ψ, sm, sn, hu, hv, hφ, hψ, ?_⟩
  intro σ τ _ _ A B E G hA hB hE hG k hk
  obtain ⟨α, β, r, s', ca, cb, hr, hs, eu, ev, both⟩ :=
    regularSpecialization_smoothStabilizedLift I C J D M L φ ψ sm sn hu hv A B E G hA hB hE hG
  let P := MvPolynomial (σ ⊕ τ) (doubleExtRees M L)
  let r₀ := @CommRingCat.ofHom (doubleExtRees A B) P _ _ r
  let s₀ := @CommRingCat.ofHom (doubleExtRees E G) P _ _ s'
  have : Smooth (Spec.map r₀) := hr
  refine ⟨α, β, .of P, ?_, Spec.map r₀ ≫ k, inferInstance, r₀, s₀, ca, cb, hr, hs, eu, ev, ?_⟩
  · change IsDomain P
    unfold P
    infer_instance
  intro F _ T y l ey ν x₁ y₂ t s₁ s₂ Y ht hbase tu tv diff
  obtain ⟨w, hw, hw', first, second⟩ := lift y l ey ν t s₁ s₂ ht tv diff
  have mem (i : τ) : MvPolynomial.X i ∈ G ^ 1 := by
    rw [pow_one, ← hG]
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
  let vals := fun i => y₂ ((1 : E.AssociatedGraded) ⊗ₜ[MvPolynomial τ Γ(d.P, ⊤)]
    Ideal.AssociatedGraded.mk G 1 ⟨MvPolynomial.X i, mem i⟩)
  obtain ⟨z, hz, hb, hx⟩ := both x₁ w vals hw
  let q := z.comp s'
  have monoβ (a : doubleExtRees J D) (i : ℤ × ℤ) (r : Γ(d.P, ⊤))
      (ha : a.val = AddMonoidAlgebra.single i r) :
      (β a).val = AddMonoidAlgebra.single i (MvPolynomial.C r) := by
    ext j : 2
    rw [cb, ha]
    by_cases he : i = j <;> simp [AddMonoidAlgebra.coeff_single, he]
  have eq (a : doubleExtRees J D) : q (β a) = w (ψ a) := DFunLike.congr_fun hb a
  have qu : q (u E G) = 0 := by
    have h : β (u J D) = u E G := by
      apply Subtype.ext
      rw [monoβ _ _ _ (u_val J D), u_val, map_one]
    rw [← h, eq, ← hu]
    exact (DFunLike.congr_fun hw _).trans tu
  have qv : q (v E G) = 0 := by
    have h : β (v J D) = v E G := by
      apply Subtype.ext
      rw [monoβ _ _ _ (v_val J D), v_val, map_one]
    rw [← h, eq, ← hv]
    exact (DFunLike.congr_fun hw _).trans tv
  refine ⟨z, hz, qu, qv, regularSpecialization_reesInduces J D E G hE hG β cb q qu qv y₂
    ?_ ?_ ?_ (fun i a ha _ => hx i a ha)⟩
  · intro r
    have h : ψ (algebraMap Γ(d.P, ⊤) _ r) = algebraMap Γ(H, ⊤) _ (g.appTop r) := by
      apply Subtype.ext
      ext j : 2
      rw [hψ]
      change g.appTop ((AddMonoidAlgebra.single (0 : ℤ × ℤ) r).coeff j) =
        (AddMonoidAlgebra.single (0 : ℤ × ℤ) (g.appTop r)).coeff j
      by_cases he : (0 : ℤ × ℤ) = j <;> simp [AddMonoidAlgebra.coeff_single, he]
    rw [eq, h, hbase]
    exact DFunLike.congr_fun hw' _
  · intro r hr a ha h
    rw [eq, first r hr a ha]
    exact dite_eq_left h
  · intro r hr a ha h
    rw [eq, second r hr a ha]
    exact dite_eq_left h

end HodgeAtoms.Stack
