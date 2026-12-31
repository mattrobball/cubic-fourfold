module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_pair_field
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.product_tangent
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_fixed

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans AlgebraicGeometry
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
/-- A discrepancy of second symbols coming from the second tangent space
can be corrected while fixing the first deformation point. -/
theorem regularSpecialization_productLift {X S : StackInGroupoids.{0}}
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
          ∀ {F : Type} [Field F] {T : Scheme.{0}} (y : T ⟶ H) (l : T ⟶ e.U)
            (_ : y ≫ h = l ≫ e.i) (ν : Γ(T, ⊤) →+* F)
            (t : doubleExtRees I C →+* F) (s₁ s₂ : Γ(d.P, ⊤) → F),
            let Y := ν.comp y.appTop.hom
            t.comp (algebraMap _ _) = Y.comp f.appTop.hom →
            t (v I C) = 0 →
            (∀ x : doubleExtRees M L →+* F, x.comp φ = t → x.comp (algebraMap _ _) = Y →
              (∀ r ∈ J, ∀ w : doubleExtRees J D,
                w.val = AddMonoidAlgebra.single (1, 0) r → x (ψ w) = s₁ r) ∧
              ∃ τ : Γ(Ω, ⊤) →ₛₗ[(l ≫ b.chartMap).appTop.hom] Γ(T, ⊤),
                ∀ r : Γ(d.i.ker.sheaf, ⊤), ∀ w : doubleExtRees J D,
                  w.val = AddMonoidAlgebra.single (0, 1) (show Γ(d.P, ⊤) from d.i.ker.sheafι.app ⊤ r) →
                  s₂ (show Γ(d.P, ⊤) from d.i.ker.sheafι.app ⊤ r) - x (ψ w) = ν (τ (Scheme.Modules.Hom.app δ ⊤
                    (Scheme.Modules.Hom.app d.i.conormalObjIsoPullbackKer.inv ⊤
                      (d.i.pullbackSections d.i.ker.sheaf ⊤ r))))) →
            ∃ w : doubleExtRees M L →+* F, w.comp φ = t ∧ w.comp (algebraMap _ _) = Y ∧
              (∀ r ∈ J, ∀ z : doubleExtRees J D,
                z.val = AddMonoidAlgebra.single (1, 0) r → w (ψ z) = s₁ r) ∧
              ∀ r ∈ D, ∀ z : doubleExtRees J D,
                z.val = AddMonoidAlgebra.single (0, 1) r → w (ψ z) = s₂ r := by
  have := d.isClosedImmersion
  obtain ⟨H, hH, hI, h, hh, hz, data⟩ := regularSpecialization_reesPairField a b π z
  refine ⟨H, hH, hI, h, hh, hz, ?_⟩
  intro I J M f g C D L hf hg
  obtain ⟨φ, ψ, sm, sn, hu, hv, hφ, hψ, lift⟩ := data I J M hf hg
  refine ⟨φ, ψ, sm, sn, hu, hv, hφ, hψ, ?_⟩
  intro F _ T y l ey ν t s₁ s₂ Y ht tv diff
  let k := pullback.fst h e.i
  let m := pullback.snd h e.i
  have hy : L ≤ RingHom.ker Y := by
    intro r hr
    have hzero : k.appTop r = 0 := hr
    have ey' : y = pullback.lift y l ey ≫ k := (pullback.lift_fst _ _ _).symm
    change ν (y.appTop r) = 0
    rw [ey', Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hzero, map_zero, map_zero]
  have hl : D ≤ L.comap g.appTop.hom := by
    intro r hr
    have hzero : d.i.appTop r = 0 := hr
    have comm : k ≫ g = (m ≫ b.chartMap) ≫ d.i := by
      unfold k g m
      rw [← Category.assoc, pullback.condition, Category.assoc, b.commutingSquare, Category.assoc]
    change k.appTop (g.appTop r) = 0
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, comm,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hzero, map_zero]
  obtain ⟨x, hx, ex, corr⟩ := lift t Y ht tv hy
  obtain ⟨hi, τ, hτ⟩ := diff x hx ex
  obtain ⟨A, deriv, van, val⟩ := regularSpecialization_productTangent hS atlas d c
    b.ambientMap a.ambientMap chart het er es h y (l ≫ b.chartMap)
    (by rw [← Category.assoc, ey, Category.assoc, b.commutingSquare, Category.assoc]) Ω δ hd τ
  obtain ⟨w, hw, he, dw⟩ := corr (ν.toAddMonoidHom.comp A) (by
    intro a r hr
    change ν (A (a * r)) = Y a * ν (A r)
    have h0 : ν (y.appTop r) = 0 := hy hr
    rw [deriv, map_add, map_mul, map_mul, h0, zero_mul, add_zero]
    rfl) (fun r _ => (congrArg ν (van r)).trans (map_zero _))
  have monoψ (z : doubleExtRees J D) (i : ℤ × ℤ) (r : Γ(d.P, ⊤))
      (eq : z.val = AddMonoidAlgebra.single i r) :
      (ψ z).val = AddMonoidAlgebra.single i (g.appTop r) := by
    ext j
    rw [hψ, eq]
    by_cases e : i = j <;> simp [AddMonoidAlgebra.coeff_single, e]
    rfl
  refine ⟨w, hw, he, ?_, ?_⟩
  · intro r hr z hz
    have hm : g.appTop r ∈ M := hg ▸ Ideal.mem_map_of_mem g.appTop.hom hr
    exact (regularSpecialization_reesFixed I C M L f.appTop.hom hf φ hφ w x
      (he.trans ex.symm) (hw.trans hx.symm) _ hm _ (monoψ z _ _ hz)).trans (hi r hr z hz)
  · intro r hr z hz
    have hr' : r ∈ d.i.ker.sections ⊤ := by
      rw [d.i.ker.sections_eq_ideal ⟨⊤, isAffineOpen_top d.P⟩, Scheme.Hom.ker_apply]
      exact hr
    let r' := d.i.ker.sectionMk r hr'
    have eq : (show Γ(d.P, ⊤) from d.i.ker.sheafι.app ⊤ r') = r :=
      d.i.ker.sheafι_app_sectionMk r hr'
    have v' := val r'
    have eqτ := hτ r' z (hz.trans (congrArg (AddMonoidAlgebra.single (0, 1)) eq.symm))
    rw [eq] at eqτ
    apply sub_left_inj.mp
    exact (dw (g.appTop r) (hl hr) _ (monoψ z _ _ hz)).trans
      (eqτ.trans (congrArg ν (v'.symm.trans (congrArg (fun z => A (g.appTop z)) eq)))).symm

end HodgeAtoms.Stack
