module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_origin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_test
public import TauCeti.AlgebraicGeometry.Curves.Node.SingularLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.rigid_chart_represents.module_pullback_transport
import Mathlib.AlgebraicGeometry.PullbackCarrier

import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.FlatBaseChange
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack
local notation "Ground" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false
open NodeAlgebra

/-- A test of the origin chart gives a pointed node model over its own
base ring. The map to the original model is the coordinate base change. -/
theorem bigJFixed_smoothing_pointed {C M : StackOver Ground} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π) {P R : Type} [CommRing P] [CommRing R]
    (t : P) {T : Scheme.{0}} [IsAffine T]
    (b : Spec (.of P) ⟶ A.chart.base) (g : T ⟶ A.chart.curve)
    (ψ : T ⟶ Spec (.of (NodeAlgebra P t))) [Etale b] [Etale g] [Etale ψ]
    (he : g ≫ A.chart.family = ψ ≫ Spec.algebraMap P (NodeAlgebra P t) ≫ b)
    (l : pullback g A.inclusion ⟶ Spec (.of (P ⧸ Ideal.span {t})))
    (hl : pullback.fst g A.inclusion ≫ ψ =
      l ≫ Spec.map (CommRingCat.ofHom (evalZero t).toRingHom))
    (a : Spec (.of R) ⟶ pullback g A.inclusion)
    {D : Scheme.{0}} (d : D ⟶ A.chart.curve) (s : D ⟶ Spec (.of R)) (δ : Spec (.of R) ⟶ D)
    (hd : IsPullback d s A.chart.family (δ ≫ d ≫ A.chart.family))
    (hδ : δ ≫ s = 𝟙 _) (hD : δ ≫ d = (a ≫ pullback.snd g A.inclusion) ≫ A.inclusion) :
    ∃ (φ : P →+* R) (ht : φ t = 0),
      Spec.map (CommRingCat.ofHom φ) = (a ≫ l) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {t}))) ∧
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B) (k : Spec (.of B) ⟶ D)
      (σ : B →ₐ[R] R) (x y : B) (hxy : x*y = 0) (u : Spec (.of B) ⟶ T),
      let j := Spec.map (CommRingCat.ofHom (NodeAlgebra.lift (0 : R) x y
        (by rw [hxy,map_zero])).toRingHom)
      let α := Spec.map (CommRingCat.ofHom σ.toRingHom)
      Etale k ∧ k ≫ s = Spec.algebraMap R B ∧ α ≫ k = δ ∧
      σ x = 0 ∧ σ y = 0 ∧ Etale j ∧ α ≫ u = a ≫ pullback.fst g A.inclusion ∧ u ≫ g = k ≫ d ∧
      IsPullback u j ψ (Spec.map (CommRingCat.ofHom (NodeAlgebra.mapRingHom φ ht))) := by
  obtain ⟨v,hv⟩ := Spec.map_surjective (a ≫ l)
  let φ := v.hom.comp (Ideal.Quotient.mk (Ideal.span {t}))
  have ht : φ t = 0 := by simp [φ]
  refine ⟨φ,ht,by rw [← hv,← Spec.map_comp]; rfl,?_⟩
  let w := a ≫ pullback.fst g A.inclusion
  have hw : w ≫ g = δ ≫ d := by simp [w,hD,pullback.condition]
  let o := NodeAlgebra.lift (0 : R) (0 : R) 0 (by simp)
  have ho : w ≫ ψ = Spec.map (CommRingCat.ofHom o.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (NodeAlgebra.mapRingHom φ ht)) := by
    unfold w
    rw [Category.assoc,hl,← Category.assoc,← hv,← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply NodeAlgebra.ringHom_ext
    · intro z
      change v.hom (evalZero t (algebraMap P _ z)) = o (NodeAlgebra.mapRingHom φ ht _)
      rw [AlgHom.commutes,NodeAlgebra.mapRingHom_algebraMap,AlgHom.commutes]
      rfl
    · change v.hom (evalZero t (coord t 0)) = o (NodeAlgebra.mapRingHom φ ht (coord t 0))
      simp [o]
    · change v.hom (evalZero t (coord t 1)) = o (NodeAlgebra.mapRingHom φ ht (coord t 1))
      simp [o]
  have H : δ ≫ d ≫ A.chart.family = Spec.map (CommRingCat.ofHom φ) ≫ b := by
    rw [← Category.assoc,← hw,Category.assoc,he,← Category.assoc,ho,
      Category.assoc,← Category.assoc _ _ b,(bigJFixed_smoothing_baseChange φ ht).flip.w,
      ← Category.assoc,← Category.assoc]
    have h : Spec.map (CommRingCat.ofHom o.toRingHom) ≫ Spec.algebraMap R (NodeAlgebra R 0) = 𝟙 _ := by
      unfold Spec.algebraMap
      rw [← Spec.map_comp,← Spec.map_id]
      apply congrArg Spec.map
      ext z
      exact o.commutes z
    rw [h,Category.id_comp]
  rw [H] at hd
  exact bigJFixed_smoothing_test t φ ht A.chart.family b g ψ (by rw [Category.assoc]; exact he)
    d s δ hd hδ w hw ho
end HodgeAtoms.Stack
