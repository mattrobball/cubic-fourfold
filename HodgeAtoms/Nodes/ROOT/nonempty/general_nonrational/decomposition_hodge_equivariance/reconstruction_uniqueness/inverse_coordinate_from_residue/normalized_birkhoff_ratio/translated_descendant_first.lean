module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution

import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.finsum
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.graded_basis_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.first_fiber_shifted_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.translated_descendant_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.translated_descendant_raw_lists
import TauCeti.Algebra.BigOperators.Finprod
public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical DirectSum

namespace HodgeAtoms

set_option autoImplicit false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- For two descendant matrix evaluations at translated bulk points `gen (ι a) + emb (c a)` and
`f (ι a) + emb (c a)` along an injection `ι : J → K` matching the homogeneous basis parities,
with `f` parity-preserving and vanishing at the curve/bulk origin `(0, 0)`, the normalized `z⁻¹`
coefficient (with its curve/bulk origin removed) of each entry of the second evaluation is
obtained from that of the first by the ordered signed Novikov substitution by `f`. -/
theorem translatedDescendant_firstCoefficient
    {J K Λ : Type} [Fintype J] [Fintype K] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : J → ℕ) (hb : ∀ a, ∃ x, b a = DirectSum.of _ (δ a) x)
    (degree : K → ℤ) (p : K → ZMod 2) (hp : ∀ i, Odd (degree i) ↔ p i = 1)
    (D : AddSubmonoid Λ) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ C : ℝ, {d | e d < C}.Finite)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexpD : ∀ d, (exponent d).1 ∈ D)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (ι : J → K) (hι : Function.Injective ι)
    (hδ : ∀ a, (δ a : ZMod 2) = p (ι a))
    (c : J → LaurentSeries ℂ)
    (f : K → 𝒮(p,e,LaurentSeries ℂ))
    (hf0 : ∀ a, ((f a).coeff 0).coeff 0 = 0)
    (hfpar : ∀ a d m, ((f a).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p a)
    (M M' : Matrix J J (𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))))
    (hM : IsDescendantMatrixEvaluation Y b degree p D e exponent character
      (fun a =>
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (ι a)) +
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (c a))) M)
    (hM' : IsDescendantMatrixEvaluation Y b degree p D e exponent character
      (fun a =>
        f (ι a) +
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (c a))) M')
    (i j : J) (az bz : 𝒮(p,e,LaurentSeries ℂ))
    (haz : ∀ d m k, ((az.coeff d).coeff m).coeff k =
      if d = 0 ∧ m = 0 then 0 else ((((M i j).coeff d).coeff m).coeff k).coeff (-1))
    (hbz : ∀ d m k, ((bz.coeff d).coeff m).coeff k =
      if d = 0 ∧ m = 0 then 0 else ((((M' i j).coeff d).coeff m).coeff k).coeff (-1)) :
    NovikovSuperSubstitution p e f az bz := by
  classical
  let extract (X : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))) : 𝒮(p,e,LaurentSeries ℂ) :=
    { coeff := fun d =>
        { coeff := fun m =>
            { coeff := fun k => (((X.coeff d).coeff m).coeff k).coeff (-1)
              isPWO_support' := ((X.coeff d).coeff m).isPWO_support.mono fun k hk => by
                rw [Function.mem_support] at hk
                rw [HahnSeries.mem_support]
                intro h0; apply hk; rw [h0]; simp }
          coeff_eq_zero_of_not_oddSquarefree := fun hm => by
            apply HahnSeries.ext; funext k
            rw [(X.coeff d).coeff_eq_zero_of_not_oddSquarefree hm]
            simp }
      finite_lt := fun C =>
        (X.finite_lt C).subset fun d hd =>
          ⟨fun h0 => hd.1 (TauCeti.SuperMvPowerSeries.ext (funext fun m => by
            apply HahnSeries.ext; funext k
            have hdm : (X.coeff d).coeff m = 0 := by
              rw [h0]; exact TauCeti.SuperMvPowerSeries.coeff_zero m
            show (((X.coeff d).coeff m).coeff k).coeff (-1) = 0
            rw [hdm]; simp)), hd.2⟩ }
  let azFull : 𝒮(p,e,LaurentSeries ℂ) := extract (M i j)
  let bzFull : 𝒮(p,e,LaurentSeries ℂ) := extract (M' i j)
  have hazFull : ∀ d m k, ((azFull.coeff d).coeff m).coeff k =
      ((((M i j).coeff d).coeff m).coeff k).coeff (-1) := fun _ _ _ => rfl
  have hbzFull : ∀ d m k, ((bzFull.coeff d).coeff m).coeff k =
      ((((M' i j).coeff d).coeff m).coeff k).coeff (-1) := fun _ _ _ => rfl

  have hp' : ∀ k, (degree k : ZMod 2) = p k := by
    intro k
    have h1 : (degree k : ZMod 2) = 1 ↔ p k = 1 :=
      ZMod.intCast_eq_one_iff_odd.trans (hp k)
    have h2 : ∀ a b : ZMod 2, (a = 1 ↔ b = 1) → a = b := by decide
    exact h2 _ _ h1

  have hfull : NovikovSuperSubstitution p e f azFull bzFull := by
    rw [isDescendantMatrixEvaluation_iff, isDescendantCoefficientFamily_iff] at hM'
    obtain ⟨δ', hb', heval⟩ := hM'
    have hδeq : δ = δ' := by
      funext a
      by_contra hn
      obtain ⟨x, hx⟩ := hb' a
      have hzero := gradedBasis_repr_of_ne b δ hb (δ' a) x a hn
      rw [← hx, Module.Basis.repr_self, Finsupp.single_eq_same] at hzero
      exact one_ne_zero hzero
    subst δ'
    obtain ⟨B, cor, hB, ht⟩ := (ordinaryFourierSolutionValue_def_rawTerm ..).mp (heval j)
    let _ : LinearOrder J := LinearOrder.lift' ι hι
    let oIso := Fintype.orderIsoFinOfCardEq J rfl
    let o : Fin (Fintype.card J) ≃ J := oIso.toEquiv
    have hιo : ∀ a b, a ≤ b ↔ ι (o a) ≤ ι (o b) := fun a b => oIso.le_iff_le.symm
    let b' := b.reindex o.symm
    have hbo : ∀ a, ∃ x, b' a = DirectSum.of _ ((δ ∘ o) a) x := by
      intro a
      dsimp only [b']
      rw [Module.Basis.reindex_apply, Equiv.symm_symm]
      exact hb (o a)
    rw [NovikovSuperSubstitution_def]
    intro d m
    let prod (q : D × (K →₀ ℕ)) := (azFull.coeff q.1).coeff q.2 *
      (((TauCeti.NovikovSeries.single q.1 1) *
        ((q.2.support.sort.map fun a => f a ^ q.2 a).prod)).coeff d).coeff m
    have hf : (Function.support prod).Finite :=
      (novikovSuper_monomials_finite hpos hfin f hf0 d m).subset fun q hq hz =>
        hq (by unfold prod; rw [hz, mul_zero])
    refine ⟨hf, ?_⟩
    apply HahnSeries.ext
    funext k
    obtain ⟨hfinT, hval⟩ := ht (Fintype.card J) b' (δ ∘ o) hbo (d.val, k) m (-1)
    let S := (Λ × ℤ) × (K →₀ ℕ)
    let T := effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin (Fintype.card J) ×
      S × List (Fin (Fintype.card J) × S)
    let maskOf (factors : List (Fin (Fintype.card J) × S)) :
        List (Fin (Fintype.card J) × Option ℤ) :=
      factors.map fun x => (x.1, if x.2.1.1 = 0 ∧ x.2.2 = 0 then some x.2.1.2 else none)
    let key (t : T) : D × (K →₀ ℕ) :=
      (⟨(exponent t.1).1, hexpD t.1⟩,
        (((maskOf t.2.2.2.2).filter fun x => x.2.isNone).map fun x => ι (o x.1) :
          Multiset K).toFinsupp)
    let coord : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ] ℂ :=
      (Finsupp.lapply i).comp b.repr.toLinearMap
    let get : LaurentSeries ℂ →+ ℂ :=
      { toFun := fun a => a.coeff k
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let sign := (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i)
    have hfib : ∀ q : D × (K →₀ ℕ),
        coord (∑ᶠ t : {t // key t = q},
          ordinaryFourierSolutionRawTerm degree exponent character b' (δ ∘ o) B cor
            (fun l n => if h : l.1 ∈ D then
              ∑ a, ((((f (ι a) + TauCeti.NovikovSeries.single 0
                (TauCeti.SuperMvPowerSeries.C p
                  (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (c a))).coeff ⟨l.1, h⟩).coeff n).coeff l.2) • b a
              else 0)
            (fun l n => if l = 0 ∧ n = 0 then Polynomial.C (b j) else 0)
            (d.val, k) m (-1) t.val) =
        sign * get (prod q) := by
      intro q
      let u' (a : J) : 𝒮(p,e,LaurentSeries ℂ) :=
        f (ι a) +
        TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (c a))
      let bulk (l : Λ × ℤ) (n : K →₀ ℕ) :=
        if h : l.1 ∈ D then ∑ a, ((((u' a).coeff ⟨l.1, h⟩).coeff n).coeff l.2) • b a else 0
      let term := ordinaryFourierSolutionRawTerm degree exponent character b' (δ ∘ o) B cor bulk
        (fun l n => if l = 0 ∧ n = 0 then Polynomial.C (b j) else 0) (d.val, k) m (-1)
      let U := {t // key t = q}
      let exp₂ (t : U) : ℤ := (exponent t.val.1).2 + ((maskOf t.val.2.2.2.2).map fun x => x.2.getD 0).sum
      let F (t : U) := term t.val
      let A := (azFull.coeff q.1).coeff q.2
      let V := (((TauCeti.NovikovSeries.single q.1 1) *
        ((q.2.support.sort.map fun a => f a ^ q.2 a).prod)).coeff d).coeff m
      have hF : (Function.support F).Finite :=
        hfinT.preimage (Subtype.val_injective.injOn (s := _))
      let G (r : ℤ) := ∑ᶠ t : {t // exp₂ t = r}, F t.val
      have hG : Function.HasFiniteSupport G := by
        apply (hF.image exp₂).subset
        intro r hr
        by_contra hn
        apply hr
        exact finsum_eq_zero_of_forall_eq_zero fun t => by
          by_contra hne
          exact hn ⟨t.val, hne, t.property⟩
      have hg (r : ℤ) : coord (G r) = sign * (A.coeff r * V.coeff (k - r)) := by
        obtain ⟨hCfin, hCeq⟩ := translatedDescendant_firstFiber_generic Y b δ hb degree p hp D e
          exponent character ι hι hδ o hιo c M hM i j B cor hB q r
        let MData := effectiveNumericalCurveClasses Y.structureMap ×
          List (Fin (Fintype.card J) × Option ℤ)
        let data (t : {t // exp₂ t = r}) : MData := (t.val.val.1, maskOf t.val.val.2.2.2.2)
        let odd (a : Fin (Fintype.card J)) := decide (δ (o a) % 2 = 1)
        let C (s : MData) : ℂ :=
          if (exponent s.1).1 = q.1.val ∧
              (exponent s.1).2 + (s.2.map fun x => x.2.getD 0).sum = r ∧
              (s.2.map Prod.fst).Pairwise (· ≤ ·) ∧
              ((s.2.filter fun x => x.2.isNone).map fun x => ι (o x.1)) = q.2.toMultiset.sort
          then
            character s.1 *
            (s.2.map fun x => match x.2 with
              | some l₂ => (c (o x.1)).coeff l₂
              | none => 1).prod *
            b.repr (genusZeroFundamentalSolution B b' odd cor (b j) (odd (o.symm j)) s.1
              ((s.2.map Prod.fst : Multiset (Fin (Fintype.card J))).toFinsupp) 1) i
          else 0
        have hCfin' : (Function.support C).Finite := hCfin
        have hCeq' : (-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i) * (∑ᶠ s, C s) =
            ((((M i j).coeff q.1).coeff q.2).coeff r).coeff (-1) := hCeq
        have hinj : Function.Injective (fun t : {t // exp₂ t = r} => t.val.val) :=
          fun _ _ h => Subtype.ext (Subtype.ext h)
        have hF' : (Function.support (fun t : {t // exp₂ t = r} => term t.val.val)).Finite :=
          hfinT.preimage hinj.injOn
        let G' (s : MData) := ∑ᶠ t : {t // data t = s}, term t.val.val.val
        have hG' : Function.HasFiniteSupport G' := by
          apply (hF'.image data).subset
          intro s hs
          by_contra hn
          apply hs
          exact finsum_eq_zero_of_forall_eq_zero fun t => by
            by_contra hne
            exact hn ⟨t.val, hne, t.property⟩
        let gLin : ℂ →+ ℂ :=
          { toFun := fun x => sign * ((-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i) * x * V.coeff (k - r))
            map_zero' := by simp
            map_add' := fun _ _ => by ring }
        have hsub : coord (G r) = gLin (∑ᶠ s, C s) := by
          change coord (∑ᶠ t : {t // exp₂ t = r}, term t.val.val) = gLin (∑ᶠ s, C s)
          rw [← TauCeti.finsum_fiberwise data _ hF', map_finsum coord hG', map_finsum gLin hCfin']
          refine finsum_congr fun s => ?_
          have hraw := translatedDescendant_firstFiber_rawLists Y b δ degree p hp D e exponent hexpD
            character ι o hιo c f hf0 hfpar i j B cor d m k q r s hfinT
          have hshift := firstFiber_shiftedProduct degree p hp' D e hpos hfin f d m k q r
          dsimp only at hshift
          rw [hshift] at hraw
          exact hraw
        rw [hsub]
        dsimp only [gLin]
        change sign * ((-1 : ℂ) ^ (TauCeti.oddDegree p q.2 * δ i) * (∑ᶠ s, C s) * V.coeff (k - r)) =
          sign * (A.coeff r * V.coeff (k - r))
        rw [hCeq']
      change coord (∑ᶠ t, F t) = sign * (A * V).coeff k
      rw [← TauCeti.finsum_fiberwise exp₂ F hF, map_finsum coord hG]
      let P := Finset.antidiagonal A.isPWO_support V.isPWO_support k
      have hP (x : ℤ × ℤ) (hx : x ∈ P) : x.1 + x.2 = k :=
        (Finset.mem_antidiagonal.mp hx).2.2
      have hs : Function.support (fun r => coord (G r)) ⊆ ↑(P.image Prod.fst) := by
        intro r hr
        rw [Function.mem_support, hg] at hr
        have hn := right_ne_zero_of_mul hr
        exact Finset.mem_image.mpr ⟨(r, k - r), Finset.mem_antidiagonal.mpr
          ⟨left_ne_zero_of_mul hn, right_ne_zero_of_mul hn, by simp⟩, rfl⟩
      have hinj : Set.InjOn Prod.fst (↑P : Set (ℤ × ℤ)) := by
        intro a ha b' hb' he
        have ha' := hP a ha
        have hb'' := hP b' hb'
        exact Prod.ext he (by omega)
      rw [finsum_eq_sum_of_support_subset _ hs, Finset.sum_image hinj, HahnSeries.coeff_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' := hP x hx
      rw [hg, show k - x.1 = x.2 by omega]
    have hs : Function.HasFiniteSupport
        (fun q => ∑ᶠ t : {t // key t = q},
          ordinaryFourierSolutionRawTerm degree exponent character b' (δ ∘ o) B cor
            (fun l n => if h : l.1 ∈ D then
              ∑ a, ((((f (ι a) + TauCeti.NovikovSeries.single 0
                (TauCeti.SuperMvPowerSeries.C p
                  (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (c a))).coeff ⟨l.1, h⟩).coeff n).coeff l.2) • b a
              else 0)
            (fun l n => if l = 0 ∧ n = 0 then Polynomial.C (b j) else 0)
            (d.val, k) m (-1) t.val) := by
      apply (hfinT.image key).subset
      intro q hq
      by_contra hn
      apply hq
      exact finsum_eq_zero_of_forall_eq_zero fun t => by
        by_contra hne
        exact hn ⟨t.val, hne, t.property⟩
    have hgather : coord (∑ᶠ t,
        ordinaryFourierSolutionRawTerm degree exponent character b' (δ ∘ o) B cor
          (fun l n => if h : l.1 ∈ D then
            ∑ a, ((((f (ι a) + TauCeti.NovikovSeries.single 0
              (TauCeti.SuperMvPowerSeries.C p
                (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) (c a))).coeff ⟨l.1, h⟩).coeff n).coeff l.2) • b a
            else 0)
          (fun l n => if l = 0 ∧ n = 0 then Polynomial.C (b j) else 0)
          (d.val, k) m (-1) t) = sign * get (∑ᶠ q, prod q) := by
      rw [← TauCeti.finsum_fiberwise key _ hfinT, map_finsum coord hs]
      let gLin : LaurentSeries ℂ →+ ℂ := (LinearMap.mul ℂ ℂ sign).toAddMonoidHom.comp get
      change _ = gLin (∑ᶠ q, prod q)
      rw [map_finsum gLin hf]
      exact finsum_congr hfib
    rw [← hval, dite_eq_left d.property] at hgather
    change ((bzFull.coeff d).coeff m).coeff k = get (∑ᶠ q, prod q)
    apply mul_left_cancel₀ (show sign ≠ 0 by unfold sign; exact pow_ne_zero _ (by norm_num))
    rw [hbzFull, ← hgather, map_sum, Finset.sum_eq_single i]
    · rw [map_smul]
      have hi : coord (b i) = 1 := by
        change b.repr (b i) i = 1
        simp
      rw [hi, smul_eq_mul, mul_one]
    · intro a _ ha
      rw [map_smul]
      have hi : coord (b a) = 0 := by
        change b.repr (b a) i = 0
        simp [Ne.symm ha]
      rw [hi, smul_zero]
    · simp

  have horig : (bzFull.coeff 0).coeff 0 = (azFull.coeff 0).coeff 0 :=
    novikovSuperSubstitution_origin hpos hf0 hfull

  have haz_eq : ∀ d m, (az.coeff d).coeff m =
      if d = 0 ∧ m = 0 then 0 else (azFull.coeff d).coeff m := by
    intro d m
    apply HahnSeries.ext; funext k
    rw [haz d m k]
    by_cases h0 : d = 0 ∧ m = 0
    · rw [ite_eq_left h0, ite_eq_left h0, HahnSeries.coeff_zero]
    · rw [ite_eq_right h0, ite_eq_right h0, hazFull d m k]

  have hbz_eq : ∀ d m, (bz.coeff d).coeff m =
      if d = 0 ∧ m = 0 then 0 else (bzFull.coeff d).coeff m := by
    intro d m
    apply HahnSeries.ext; funext k
    rw [hbz d m k]
    by_cases h0 : d = 0 ∧ m = 0
    · rw [ite_eq_left h0, ite_eq_left h0, HahnSeries.coeff_zero]
    · rw [ite_eq_right h0, ite_eq_right h0, hbzFull d m k]

  rw [NovikovSuperSubstitution_def] at hfull ⊢
  intro d m
  obtain ⟨hfinF, hsumF⟩ := hfull d m
  let termF (q : D × (K →₀ ℕ)) : LaurentSeries ℂ := (azFull.coeff q.1).coeff q.2 *
    (((TauCeti.NovikovSeries.single q.1 1) *
      ((q.2.support.sort.map fun a => f a ^ q.2 a).prod)).coeff d).coeff m
  let termN (q : D × (K →₀ ℕ)) : LaurentSeries ℂ := (az.coeff q.1).coeff q.2 *
    (((TauCeti.NovikovSeries.single q.1 1) *
      ((q.2.support.sort.map fun a => f a ^ q.2 a).prod)).coeff d).coeff m
  have htermN_eq : ∀ q : D × (K →₀ ℕ), termN q = if q = (0, 0) then 0 else termF q := by
    intro q
    dsimp only [termN, termF]
    rw [haz_eq q.1 q.2]
    by_cases hq : q = (0, 0)
    · have hq' : q.1 = 0 ∧ q.2 = 0 := ⟨congrArg Prod.fst hq, congrArg Prod.snd hq⟩
      rw [ite_eq_left hq', ite_eq_left hq, zero_mul]
    · have hq' : ¬ (q.1 = 0 ∧ q.2 = 0) := fun h => hq (Prod.ext h.1 h.2)
      rw [ite_eq_right hq', ite_eq_right hq]
  have hfinN : (Function.support termN).Finite := by
    refine hfinF.subset fun q hq => ?_
    rw [Function.mem_support, htermN_eq] at hq
    by_cases h0 : q = (0, 0)
    · rw [ite_eq_left h0] at hq; exact absurd rfl hq
    · rw [ite_eq_right h0] at hq; exact hq
  refine ⟨hfinN, ?_⟩
  let Sfin : Finset (D × (K →₀ ℕ)) := insert (0, 0) hfinF.toFinset
  have hsumF_eq : ∑ᶠ q, termF q = ∑ q ∈ Sfin, termF q := by
    refine finsum_eq_sum_of_support_subset termF fun q hq => ?_
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hfinF.mem_toFinset.mpr hq))
  have hsumN_eq : ∑ᶠ q, termN q = ∑ q ∈ Sfin, termN q := by
    refine finsum_eq_sum_of_support_subset termN fun q hq => ?_
    have hqF : q ∈ Function.support termF := by
      rw [Function.mem_support, htermN_eq] at hq
      by_cases h0 : q = (0, 0)
      · rw [ite_eq_left h0] at hq; exact absurd rfl hq
      · rw [ite_eq_right h0] at hq; exact hq
    exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hfinF.mem_toFinset.mpr hqF))
  have hdiff : ∑ᶠ q, termF q = termF (0, 0) + ∑ᶠ q, termN q := by
    rw [hsumF_eq, hsumN_eq, ← Finset.add_sum_erase Sfin termF (Finset.mem_insert_self _ _),
      ← Finset.add_sum_erase Sfin termN (Finset.mem_insert_self _ _), htermN_eq (0, 0),
      ite_eq_left rfl, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [htermN_eq q, ite_eq_right (Finset.ne_of_mem_erase hq)]
  have htermF0 : termF (0, 0) = if d = 0 ∧ m = 0 then (azFull.coeff 0).coeff 0 else 0 := by
    dsimp only [termF]
    rw [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil, mul_one]
    by_cases hd : d = 0
    · subst hd
      rw [TauCeti.NovikovSeries.coeff_single_same]
      by_cases hm : m = 0
      · subst hm
        rw [ite_eq_left ⟨rfl, rfl⟩, TauCeti.SuperMvPowerSeries.coeff_one, ite_eq_left rfl, mul_one]
      · rw [ite_eq_right (fun h => hm h.2), TauCeti.SuperMvPowerSeries.coeff_one, ite_eq_right hm, mul_zero]
    · rw [ite_eq_right (fun h => hd h.1), TauCeti.NovikovSeries.coeff_single_of_ne hd,
        TauCeti.SuperMvPowerSeries.coeff_zero, mul_zero]
  rw [hbz_eq d m]
  by_cases h0 : d = 0 ∧ m = 0
  · obtain ⟨rfl, rfl⟩ := h0
    rw [ite_eq_left ⟨rfl, rfl⟩]
    rw [ite_eq_left ⟨rfl, rfl⟩] at htermF0
    have hsum0 : (azFull.coeff 0).coeff 0 = (azFull.coeff 0).coeff 0 + ∑ᶠ q, termN q := by
      calc (azFull.coeff 0).coeff 0 = (bzFull.coeff 0).coeff 0 := horig.symm
        _ = ∑ᶠ q, termF q := hsumF
        _ = (azFull.coeff 0).coeff 0 + ∑ᶠ q, termN q := by rw [hdiff, htermF0]
    exact (add_left_cancel (show (azFull.coeff 0).coeff 0 + ∑ᶠ q, termN q =
      (azFull.coeff 0).coeff 0 + 0 by rw [add_zero, ← hsum0])).symm
  · rw [ite_eq_right h0]
    rw [ite_eq_right h0] at htermF0
    rw [hsumF, hdiff, htermF0, zero_add]

end HodgeAtoms
