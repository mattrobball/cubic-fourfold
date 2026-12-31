module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_trace
import HodgeAtoms.Nodes.«def».qrr_flow.grr.complex_trace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.chow_zero_degree_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.betti_matched
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open scoped DirectSum TensorProduct Classical
open Stacks.WeilCohomology HodgeAtoms.Chow.StacksHomotopyBridge
open TauCeti.AlgebraicGeometry.Chow (ChowGroup)
namespace HodgeAtoms
open QRR
/-- The normalized rational classes of a product cycle separate into a left and
a right test against the two complex orientations. -/
theorem bigJFixed_product_cycle_pairing (L R W : SmoothProjectiveComplexVariety)
    (D E : ℕ) [SmoothOfRelativeDimension D L.over.hom] [SmoothOfRelativeDimension E R.over.hom]
    [SmoothOfRelativeDimension (D + E) W.over.hom]
    (l : W.over ⟶ L.over) (r : W.over ⟶ R.over)
    [LocallyOfFiniteType l.left] [LocallyOfFiniteType r.left]
    (hp : IsPullback l.left r.left L.over.hom R.over.hom) (i j : ℤ) :
    letI : ∀ V : SmoothProjectiveComplexVariety, IsLocallyNoetherian V.over.left :=
      fun V => LocallyOfFiniteType.isLocallyNoetherian V.over.hom
    letI : ∀ V : SmoothProjectiveComplexVariety, LocallyOfFiniteType (V.over.left ↘ Spec (.of ℂ)) :=
      fun V => inferInstanceAs (LocallyOfFiniteType V.over.hom)
    ∀ (x : ChowGroup L.over.left i) (y : ChowGroup R.over.left j),
    let c := (D : ℤ) - i
    let d := (E : ℤ) - j
    let k := i + j
    ∀ (z : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation ℂ) W.over.hom k),
    chowGroupToCodimension W.over.hom k (c + d) z =
      Stacks.Chow.codimensionIntersectionProduct ℂ W.over.hom c d
        (Stacks.Chow.codimensionGysin W.over.hom L.over.hom (Over.w l) c
          (chowGroupToCodimension L.over.hom i c (tauCeti_chowEquiv L.over.hom i x)))
        (Stacks.Chow.codimensionGysin W.over.hom R.over.hom (Over.w r) d
          (chowGroupToCodimension R.over.hom j d (tauCeti_chowEquiv R.over.hom j y))) →
    let P := fun V : SmoothProjectiveComplexVariety => TopCat.of (ComplexPoint V.over)
    let pull := fun {X X' : Over (Spec (.of ℂ))} (p : X ⟶ X') =>
      show OrdinaryCohomologyRing (ComplexPoint X') ℚ →ₐ[ℚ] OrdinaryCohomologyRing (ComplexPoint X) ℚ from ordinaryCohomologyPullback ℚ (complexAnalytification.map p).hom
    let pair := fun (V : SmoothProjectiveComplexVariety) (n : ℤ) (v : ChowGroup V.over.left n)
        (A : OrdinaryCohomologyRing (ComplexPoint V.over) ℚ) =>
      totalMixedKroneckerPairing ℚ (P V) A (projectiveCycleClassTotal V.over n (1 ⊗ₜ[ℤ] v))
    ∀ A : OrdinaryCohomologyRing (ComplexPoint L.over) ℚ, ∀ B : OrdinaryCohomologyRing (ComplexPoint R.over) ℚ,
      pair W k ((tauCeti_chowEquiv W.over.hom k).symm z) (pull l A * pull r B) =
        pair L i x A * pair R j y B := by
  intro x y c d k z hz P pull pair A B
  let obj (X : SmoothProjectiveComplexVariety) : (SmoothProjectiveScheme ℂ).FullSubcategory :=
    ⟨X.over, inferInstanceAs (Smooth X.over.hom), stacksIsProjective_of_isProjective X.over.hom⟩
  let : IsLocallyNoetherian (obj L).obj.left := LocallyOfFiniteType.isLocallyNoetherian L.over.hom
  let : IsLocallyNoetherian (obj R).obj.left := LocallyOfFiniteType.isLocallyNoetherian R.over.hom
  let : IsLocallyNoetherian (obj W).obj.left := LocallyOfFiniteType.isLocallyNoetherian W.over.hom
  let : LocallyOfFiniteType ((obj W).obj.left ↘ Spec (.of ℂ)) := inferInstanceAs (LocallyOfFiniteType W.over.hom)
  let : LocallyOfFiniteType ((obj L).obj.left ↘ Spec (.of ℂ)) := inferInstanceAs (LocallyOfFiniteType L.over.hom)
  let : LocallyOfFiniteType ((obj R).obj.left ↘ Spec (.of ℂ)) := inferInstanceAs (LocallyOfFiniteType R.over.hom)
  let l' : obj W ⟶ obj L := ObjectProperty.homMk l
  let r' : obj W ⟶ obj R := ObjectProperty.homMk r
  let ξ := trrBetti_linear (obj L) c i (1 ⊗ₜ[ℤ] x)
  let η := trrBetti_linear (obj R) d j (1 ⊗ₜ[ℤ] y)
  have hm := trrBetti_matched (D + E) l' r' c d i j k
    (by unfold c d k; omega) x y z hz (pull l A * pull r B)
  have hx := trrBetti_linear_pair (obj L) D c i (sub_add_cancel _ _) (1 ⊗ₜ[ℤ] x) A
  have hy := trrBetti_linear_pair (obj R) E d j (sub_add_cancel _ _) (1 ⊗ₜ[ℤ] y) B
  rw [trrBetti_linear_comm] at hy
  have dim (V : SmoothProjectiveComplexVariety) (n : ℕ) [SmoothOfRelativeDimension n V.over.hom] :
      IsNonemptyEquidimensional (obj V) n :=
    ⟨inferInstanceAs (Nonempty V.over.left),
      Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension n V.over.hom⟩
  have eq := bigJFixed_weil_product_trace (dim L D) (dim R E) (dim W (D+E)) l' r' hp (ξ * A) (B * η)
  obtain ⟨s,hs,ht⟩ := trrBetti_trace
  rw [trrBetti_pull l',trrBetti_pull r'] at eq
  have eq := (ht (obj W) (D+E) (dim W (D+E))
    (pull l (ξ * A) * pull r (B * η))).symm.trans eq
  rw [ht,ht,pow_add,mul_mul_mul_comm (s ^ D) _ (s ^ E)] at eq
  have eq' := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero D hs) (pow_ne_zero E hs)) eq
  refine hm.trans (Eq.trans ?_ (congrArg₂ (· * ·) hx hy).symm)
  simpa only [map_mul, mul_assoc] using! eq'

/-- Pairing an exterior cycle with an exterior complex cohomology test
multiplies the two evaluations in the original order. -/
theorem bigJFixed_product_cycle_complex (L R W : SmoothProjectiveComplexVariety)
    (D E : ℕ) [SmoothOfRelativeDimension D L.over.hom] [SmoothOfRelativeDimension E R.over.hom]
    [SmoothOfRelativeDimension (D + E) W.over.hom]
    (l : W.over ⟶ L.over) (r : W.over ⟶ R.over)
    [LocallyOfFiniteType l.left] [LocallyOfFiniteType r.left]
    (hp : IsPullback l.left r.left L.over.hom R.over.hom) (i j : ℤ) :
    letI : ∀ V : SmoothProjectiveComplexVariety, IsLocallyNoetherian V.over.left :=
      fun V => LocallyOfFiniteType.isLocallyNoetherian V.over.hom
    letI : ∀ V : SmoothProjectiveComplexVariety, LocallyOfFiniteType (V.over.left ↘ Spec (.of ℂ)) :=
      fun V => inferInstanceAs (LocallyOfFiniteType V.over.hom)
    ∀ (x : ChowGroup L.over.left i) (y : ChowGroup R.over.left j),
    let c := (D : ℤ) - i
    let d := (E : ℤ) - j
    let k := i + j
    ∀ (z : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation ℂ) W.over.hom k),
    chowGroupToCodimension W.over.hom k (c + d) z =
      Stacks.Chow.codimensionIntersectionProduct ℂ W.over.hom c d
        (Stacks.Chow.codimensionGysin W.over.hom L.over.hom (Over.w l) c
          (chowGroupToCodimension L.over.hom i c (tauCeti_chowEquiv L.over.hom i x)))
        (Stacks.Chow.codimensionGysin W.over.hom R.over.hom (Over.w r) d
          (chowGroupToCodimension R.over.hom j d (tauCeti_chowEquiv R.over.hom j y))) →
    let P := fun V : SmoothProjectiveComplexVariety => TopCat.of (ComplexPoint V.over)
    let pull := fun {X X' : Over (Spec (.of ℂ))} (p : X ⟶ X') =>
      show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom
    let pair := fun (V : SmoothProjectiveComplexVariety) (n : ℤ) (v : ChowGroup V.over.left n)
        (A : CohomologyRing V) =>
      totalMixedKroneckerPairing ℂ (P V) A (projectiveCycleClassTotal V.over n (1 ⊗ₜ[ℤ] v))
    ∀ A : CohomologyRing L, ∀ B : CohomologyRing R,
      pair W k ((tauCeti_chowEquiv W.over.hom k).symm z) (pull l A * pull r B) =
        pair L i x A * pair R j y B := by
  intro x y c d k z hz P pull pair
  let O := fun V : SmoothProjectiveComplexVariety => OrdinaryCohomologyRing (ComplexPoint V.over) ℚ
  let ι := fun V : SmoothProjectiveComplexVariety => DirectSum.map (rationalToComplexCohomology (P V))
  let : ∀ V : SmoothProjectiveComplexVariety, IsLocallyNoetherian V.over.left :=
    fun V => LocallyOfFiniteType.isLocallyNoetherian V.over.hom
  let ev (V : SmoothProjectiveComplexVariety) (n : ℤ) (v : ChowGroup V.over.left n) :
      CohomologyRing V →ₗ[ℂ] ℂ :=
    { toFun := pair V n v
      map_add' := by intros; unfold pair; rw [map_add]; rfl
      map_smul' := by intros; unfold pair; rw [map_smul]; rfl }
  let w := (tauCeti_chowEquiv W.over.hom k).symm z
  change ∀ A B, ev W k w (pull l A * pull r B) = ev L i x A * ev R j y B
  intro A
  have hA : A ∈ Submodule.span ℂ (Set.range (ι L)) := by rw [show _ = ⊤ from qrrFlowGRRComplexSpan L]; trivial
  induction hA using Submodule.span_induction with
  | zero => intro B; simp
  | add _ _ _ _ ha hb => intro B; simp only [map_add, add_mul, ha, hb]
  | smul c A _ ha =>
    intro B
    simp only [map_smul, smul_mul_assoc, ha]
  | mem _ ha =>
    obtain ⟨A,rfl⟩ := ha
    intro B
    have hB : B ∈ Submodule.span ℂ (Set.range (ι R)) := by rw [show _ = ⊤ from qrrFlowGRRComplexSpan R]; trivial
    induction hB using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ ha hb => simp only [map_add, mul_add, ha, hb]
    | smul c B _ hb =>
      simp only [map_smul, mul_smul_comm, hb]
    | mem _ hb =>
      obtain ⟨B,rfl⟩ := hb
      have hnat {V V' : SmoothProjectiveComplexVariety} (f : V.over ⟶ V'.over) (v : O V') :
          pull f (ι V' v) = ι V (ordinaryCohomologyPullback ℚ (complexAnalytification.map f).hom v) := by
        unfold pull ι
        ext n
        let p := complexAnalytification.map f
        show ((ordinaryCohomologyPullback ℂ p.hom).toLinearMap _) n =
          (DirectSum.map (rationalToComplexCohomology (P V))
            ((ordinaryCohomologyPullback ℚ p.hom).toLinearMap v)) n
        rw [ordinaryCohomologyPullback_toLinearMap, ordinaryCohomologyPullback_toLinearMap]
        dsimp only
        exact rationalToComplexCohomology_naturality p n (v n)
      change pair W k w (pull l (ι L A) * pull r (ι R B)) = pair L i x (ι L A) * pair R j y (ι R B)
      rw [hnat l, hnat r]
      unfold pair ι P w
      let : LocallyOfFiniteType (W.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (LocallyOfFiniteType W.over.hom)
      refine (congrArg (fun a : CohomologyRing W => totalMixedKroneckerPairing ℂ
        (TopCat.of (ComplexPoint W.over)) a (projectiveCycleClassTotal W.over k
          (1 ⊗ₜ[ℤ] (tauCeti_chowEquiv W.over.hom k).symm z)))
        (rationalToComplexMap_mul _ (ordinaryCohomologyPullback ℚ (complexAnalytification.map l).hom A)
          (ordinaryCohomologyPullback ℚ (complexAnalytification.map r).hom B)).symm).trans ?_
      rw [qrrFlowGRRCastPairing, qrrFlowGRRCastPairing,
        ← Rat.cast_mul]
      refine (qrrFlowGRRCastPairing (TopCat.of (ComplexPoint W.over)) _ _).trans ?_
      exact congrArg (fun t : ℚ => (t : ℂ)) (bigJFixed_product_cycle_pairing L R W D E l r hp i j x y z hz A B)

end HodgeAtoms
