module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_cycle_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_polynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal_bilinear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.product_scheme.compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_evaluation_cycle_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.product_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.chow_exterior
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open scoped DirectSum TensorProduct Classical
open Stacks.WeilCohomology HodgeAtoms.Chow.StacksHomotopyBridge
open TauCeti.AlgebraicGeometry.Chow (ChowGroup)
namespace HodgeAtoms
open QRR

local notation "Laur" => LaurentPolynomial ℂ

/-- A rational bilinear cycle operation represented by intersections of the
two pullbacks multiplies the polynomial evaluations. -/
theorem bigJFixed_product_polynomial_pairing (L R W : SmoothProjectiveComplexVariety)
    (D E : ℕ) [SmoothOfRelativeDimension D L.over.hom] [SmoothOfRelativeDimension E R.over.hom]
    [SmoothOfRelativeDimension (D + E) W.over.hom]
    (l : W.over ⟶ L.over) (r : W.over ⟶ R.over)
    [LocallyOfFiniteType l.left] [LocallyOfFiniteType r.left]
    (hp : IsPullback l.left r.left L.over.hom R.over.hom) (i j : ℤ) :
    letI : ∀ V : SmoothProjectiveComplexVariety, IsLocallyNoetherian V.over.left :=
      fun V => LocallyOfFiniteType.isLocallyNoetherian V.over.hom
    letI : ∀ V : SmoothProjectiveComplexVariety, LocallyOfFiniteType (V.over.left ↘ Spec (.of ℂ)) :=
      fun V => inferInstanceAs (LocallyOfFiniteType V.over.hom)
    let c := (D : ℤ) - i
    let d := (E : ℤ) - j
    let k := i + j
    let CH := fun (V : SmoothProjectiveComplexVariety) (n : ℤ) => ℚ ⊗[ℤ] ChowGroup V.over.left n
    ∀ M : CH L i →ₗ[ℚ] CH R j →ₗ[ℚ] CH W k,
    (∀ (x : ChowGroup L.over.left i) (y : ChowGroup R.over.left j),
      ∃ z : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation ℂ) W.over.hom k,
      M (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = 1 ⊗ₜ[ℤ] (tauCeti_chowEquiv W.over.hom k).symm z ∧
    chowGroupToCodimension W.over.hom k (c + d) z =
      Stacks.Chow.codimensionIntersectionProduct ℂ W.over.hom c d
        (Stacks.Chow.codimensionGysin W.over.hom L.over.hom (Over.w l) c
          (chowGroupToCodimension L.over.hom i c (tauCeti_chowEquiv L.over.hom i x)))
        (Stacks.Chow.codimensionGysin W.over.hom R.over.hom (Over.w r) d
          (chowGroupToCodimension R.over.hom j d (tauCeti_chowEquiv R.over.hom j y)))) →
    let P := fun V : SmoothProjectiveComplexVariety => TopCat.of (ComplexPoint V.over)
    let pull := fun {X X' : Over (Spec (.of ℂ))} (p : X ⟶ X') =>
      show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom
    let ev := fun (V : SmoothProjectiveComplexVariety) (n : ℤ) (z : CH V n) =>
      bigJFixed_componentScalar (P V) (DirectSum.lmap (fun m : ℕ =>
        TensorProduct.mk ℚ Laur (Singular.Homology ℚ (P V) m : Type) 1)
        (projectiveCycleClassTotal V.over n z))
    ∀ (x : CH L i) (y : CH R j) (A : Polynomial (CohomologyRing L)) (B : Polynomial (CohomologyRing R)),
      ev W k (M x y) (A.map (pull l).toRingHom * B.map (pull r).toRingHom) =
        ev L i x A * ev R j y B := by
  intro c d k CH M hM P pull ev x y A B
  let : ∀ V : SmoothProjectiveComplexVariety, IsLocallyNoetherian V.over.left :=
    fun V => LocallyOfFiniteType.isLocallyNoetherian V.over.hom
  let : ∀ V : SmoothProjectiveComplexVariety, LocallyOfFiniteType (V.over.left ↘ Spec (.of ℂ)) :=
    fun V => inferInstanceAs (LocallyOfFiniteType V.over.hom)
  suffices h : ∀ a b, totalMixedKroneckerPairing ℂ (P W) (pull l a * pull r b)
      (projectiveCycleClassTotal W.over k (M x y)) =
      totalMixedKroneckerPairing ℂ (P L) a (projectiveCycleClassTotal L.over i x) *
      totalMixedKroneckerPairing ℂ (P R) b (projectiveCycleClassTotal R.over j y) by
    have eq := bigJFixed_diagonalPolynomial (P L) (P R) (P W)
      (pull l).toRingHom (pull r).toRingHom
      (projectiveCycleClassTotal L.over i x) (projectiveCycleClassTotal R.over j y)
      (projectiveCycleClassTotal W.over k (M x y)) (fun _ : Unit => 0)
      (fun _ => 1) (fun _ => 1) (by intro a b; simpa using h a b) A B
    simpa using eq
  intro a b
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, add_mul, hx, hx']
  | tmul s x =>
    rw [show s ⊗ₜ[ℤ] x = s • ((1 : ℚ) ⊗ₜ[ℤ] x) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc]
    apply congrArg (s • ·)
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' =>
      simp only [map_add, mul_add, hy, hy']
    | tmul u y =>
      rw [show u ⊗ₜ[ℤ] y = u • ((1 : ℚ) ⊗ₜ[ℤ] y) by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      simp only [map_smul, mul_smul_comm]
      apply congrArg (u • ·)
      obtain ⟨z,he,hz⟩ := hM x y
      rw [he]
      exact bigJFixed_product_cycle_complex L R W D E l r hp i j x y z hz a b

open Stack TauCeti.AlgebraicGeometry
local notation "S₀" => Spec (CommRingCat.of ℂ)

/-- Exterior products on scheme stacks give the product of the polynomial tests. -/
theorem bigJFixed_product_stack_pairing (L₀ R₀ : SmoothProjectiveComplexVariety)
    (D E : ℕ) [SmoothOfRelativeDimension D L₀.over.hom] [SmoothOfRelativeDimension E R₀.over.hom] :
    let L := L₀.over
    let R := R₀.over
    letI : IsLocallyNoetherian L.left := LocallyOfFiniteType.isLocallyNoetherian L.hom
    letI : IsLocallyNoetherian R.left := LocallyOfFiniteType.isLocallyNoetherian R.hom
    letI : LocallyOfFiniteType (L.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType L.hom)
    letI : LocallyOfFiniteType (R.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType R.hom)
    let T : Over S₀ := Over.mk (pullback.fst L.hom R.hom ≫ L.hom)
    ∀ [AlgebraicGeometry.IsIntegral T.left] [IsLocallyNoetherian T.left] [IsProjective T.hom]
      [LocallyOfFiniteType T.hom] [LocallyOfFiniteType (T.left ↘ S₀)]
      [SmoothOfRelativeDimension (D+E) T.hom]
      (hL : IsSeparatedDMFiniteType (schemeOverStack L))
      (hR : IsSeparatedDMFiniteType (schemeOverStack R))
      (hT : IsSeparatedDMFiniteType (schemeOverStack T))
      (x : StackOver.Hom (schemeOverStack T) (schemeOverStack L))
      (_ : x.left = schemeStackMap (pullback.fst L.hom R.hom))
      (y : StackOver.Hom (schemeOverStack T) (schemeOverStack R))
      (_ : y.left = schemeStackMap (pullback.snd L.hom R.hom))
      (prod : IsTwoCartesian x.left y.left (schemeOverStack L).toBase (schemeOverStack R).toBase),
    ∀ i j : ℤ,
    let l : T ⟶ L := Over.homMk (pullback.fst L.hom R.hom) rfl
    let r : T ⟶ R := Over.homMk (pullback.snd L.hom R.hom) pullback.condition.symm
    let k := i + j
    let ev := fun (X : Over S₀) [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left]
        [IsProjective X.hom] [LocallyOfFiniteType (X.left ↘ S₀)] (n : ℤ)
        (v : rationalChowGroup (schemeStack X.left) n) =>
      bigJFixed_componentScalar (TopCat.of (ComplexPoint X)) (DirectSum.lmap (fun m : ℕ =>
        TensorProduct.mk ℚ Laur (Singular.Homology ℚ (TopCat.of (ComplexPoint X)) m : Type) 1)
        (projectiveCycleClassTotal X n ((chowGroupSchemeStackHom ℂ X.left n).toIntLinearMap.baseChange ℚ v)))
    let pull := fun {X X' : Over S₀} (p : X ⟶ X') =>
      show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from
        ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom
    ∀ (u : rationalChowGroup (schemeStack L.left) i) (v : rationalChowGroup (schemeStack R.left) j)
      (A : Polynomial (CohomologyRing L₀)) (B : Polynomial (CohomologyRing R₀)),
      ev T k ((bigJFixed_chow_product hL hR hT x y prod i j).exists.choose u v)
        (A.map (pull l).toRingHom * B.map (pull r).toRingHom) =
      ev L i u A * ev R j v B := by
  intro L R T ti tn tp tf tg ts hL hR hT x hx y hy prod i j l r k ev pull u v A B
  let : IsLocallyNoetherian L.left := LocallyOfFiniteType.isLocallyNoetherian L.hom
  let : IsLocallyNoetherian R.left := LocallyOfFiniteType.isLocallyNoetherian R.hom
  let : LocallyOfFiniteType (L.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType L.hom)
  let : LocallyOfFiniteType (R.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType R.hom)
  let : IsProper l.left := inferInstanceAs (IsProper (pullback.fst L.hom R.hom))
  let : IsProper r.left := inferInstanceAs (IsProper (pullback.snd L.hom R.hom))
  let : Smooth T.hom := SmoothOfRelativeDimension.smooth (D+E) _
  let T₀ : SmoothProjectiveComplexVariety := { scheme := T.left, structureMap := T.hom }
  let : SmoothOfRelativeDimension (D+E) T₀.over.hom := ts
  let c := (D : ℤ) - i
  let d := (E : ℤ) - j
  let rel := fun (u : TauCeti.AlgebraicGeometry.Chow.ChowGroup L.left i)
      (v : TauCeti.AlgebraicGeometry.Chow.ChowGroup R.left j)
      (z : Stacks.Chow.chowGroup (Stacks.Chow.fieldChowSituation ℂ) T.hom k) =>
        chowGroupToCodimension T.hom k (c + d) z =
          Stacks.Chow.codimensionIntersectionProduct ℂ T.hom c d
            (Stacks.Chow.codimensionGysin T.hom L.hom (Over.w l) c
              (chowGroupToCodimension L.hom i c (tauCeti_chowEquiv L.hom i u)))
            (Stacks.Chow.codimensionGysin T.hom R.hom (Over.w r) d
              (chowGroupToCodimension R.hom j d (tauCeti_chowEquiv R.hom j v)))
  let G := (bigJFixed_chow_product hL hR hT x y prod i j).exists.choose
  obtain ⟨M,hM,hz⟩ := bigJFixed_diagonal_transport (chowGroupSchemeStackHom ℂ L.left i)
    (chowGroupSchemeStackHom ℂ R.left j) (chowGroupSchemeStackHom ℂ T.left k)
    (exists_addEquiv_chowGroup_schemeStack ℂ L.left i).choose
    (exists_addEquiv_chowGroup_schemeStack ℂ R.left j).choose
    (chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom ℂ L.left i)
    (chowGroupSchemeStackHom_eq_chosen_toAddMonoidHom ℂ R.left j)
    (tauCeti_chowEquiv T.hom k) rel G
    (by
      intro a b
      refine ⟨_,trrProduct_scheme L R hL hR hT x hx y hy prod i j a b,?_⟩
      exact trrChow_exterior (k := ℂ) L.hom R.hom
        (Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension D L.hom)
        (Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.relativeDimension E R.hom)
        i j c d (by unfold c; omega) (by unfold d; omega) _ _)
  have hh := bigJFixed_product_polynomial_pairing L₀ R₀ T₀ D E l r
    (IsPullback.of_hasPullback _ _) i j M hz
    ((chowGroupSchemeStackHom ℂ L.left i).toIntLinearMap.baseChange ℚ u)
    ((chowGroupSchemeStackHom ℂ R.left j).toIntLinearMap.baseChange ℚ v) A B
  erw [hM u v] at hh
  exact hh

end HodgeAtoms
