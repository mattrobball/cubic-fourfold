module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_words
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P(" X ")" => Polynomial (OrdinaryCohomologyRing (ComplexPoint X) ℂ)
local notation "θ(" X ")" => (ordinaryCohomologyParity (ComplexPoint X)).toRingEquiv.toRingHom
local notation "pb(" p ")" => ((fun {X X' : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ X') =>
  show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from
    ordinaryCohomologyPullback ℂ (complexAnalytification.map f).hom) p)
local notation "pm(" f ")" => Polynomial.mapRingHom (pb(f)).toRingHom
local notation "Laur" => LaurentPolynomial ℂ

/-- Factor the full arm integral against the basis word pulled back
from the simultaneous endpoint. The final arm supplies the seed. -/
theorem bigJFixed_product_integral {m : ℕ} (F : Over S)
    (K : Fin (m+1) → Over S) (a : ∀ i, K i ⟶ F)
    (L : ∀ k, (Fin k → Fin m) → Over S)
    (p : ∀ k (e : Fin (k+1) → Fin m), L (k+1) e ⟶ L k (fun i => e i.succ))
    (q : ∀ k (e : Fin (k+1) → Fin m), L (k+1) e ⟶ K (e 0).castSucc)
    (r : ∀ k e, (i : Fin k) → (L k e ⟶ K (e i).castSucc)) (s : ∀ k e, L k e ⟶ K (Fin.last m))
    (proj : ∀ k e, r (k+1) e 0 = q k e ∧
        (∀ i : Fin k, r (k+1) e i.succ = p k e ≫ r k (fun j => e j.succ) i) ∧
        s (k+1) e = p k e ≫ s k (fun j => e j.succ))
    (A : ∀ i, P(K i)) (d : Fin (m+1) → ℕ)
    (ha : ∀ i, (A i).map θ(K i) = (-1 : ℂ)^d i • A i)
    (arm : ∀ i, P(K i) → Laur) (ev : ∀ k e, P(L k e) → Laur)
    (base : ∀ e x, ev 0 e (pm(s 0 e) x) = arm (Fin.last m) x)
    (even : ∀ k e x, ev k e (x.map θ(L k e)) = ev k e x)
    (step : ∀ k e x y, ev (k+1) e (pm(p k e) x * pm(q k e) y) =
      ev k (fun j => e j.succ) x * arm (e 0).castSucc y) :
    let R : ∀ i, L m id ⟶ K i := Fin.snoc (α := fun i => L m id ⟶ K i) (r m id) (s m id)
    let B := fun i => pm(R i) (A i)
    let π := fun i => (Over.homMk (WidePullback.π (fun _ : Fin (m+1) => F.hom) i)
      (WidePullback.π_arrow _ _) : schemePower F (m+1) ⟶ F)
    let g := schemePowerLift F (m+1) (fun i => R i ≫ a i)
    (∀ i, (B i).map θ(L m id) = (-1 : ℂ)^d i • B i) ∧
    ∀ φ : Fin (m+1) → OrdinaryCohomologyRing (ComplexPoint F) ℂ,
      ev m id ((List.ofFn B).prod * (List.ofFn fun i =>
        Polynomial.C (pb(g) (pb(π i) (φ i)))).reverse.prod) =
        ∏ i, arm i (A i * Polynomial.C (pb(a i) (φ i))) := by
  intro R B π g
  refine ⟨fun i => (bigJFixed_polynomial_pull_parity _ _).2 _ (ha i),?_⟩
  intro φ
  let D := fun i => Polynomial.C (pb(a i) (φ i))
  let X := fun (W : ∀ i, P(K i)) k e =>
    Fin.snoc (α := fun _ : Fin (k+1) => P(L k e))
      (fun i => pm(r k e i) (W (e i).castSucc)) (pm(s k e) (W (Fin.last m)))
  have comp {U V W : Over S} (f : U ⟶ V) (h : V ⟶ W) (x : P(W)) :
      pm(f ≫ h) x = pm(f) (pm(h) x) := by
    simp only [Polynomial.coe_mapRingHom,Polynomial.map_map]
    congr 1
    apply RingHom.ext
    intro z
    rw [Functor.map_comp]
    exact ordinaryCohomologyPullback_comp _ _ _
  have full (W : ∀ i, P(K i)) : (fun i => pm(R i) (W i)) = X W m id := by
    funext i
    cases i using Fin.lastCases <;> simp only [R,X,Fin.snoc_castSucc,Fin.snoc_last,id_eq]
  have basis : (fun i => Polynomial.C (pb(g) (pb(π i) (φ i)))) = X D m id := by
    rw [← full]
    funext i
    have eq : g ≫ π i = R i ≫ a i := Over.OverMorphism.ext
      (WidePullback.lift_π (fun _ : Fin (m+1) => F.hom) (L m id).hom
        (fun i => (R i ≫ a i).left) (fun i => Over.w _) i)
    have he := comp g (π i) (Polynomial.C (φ i))
    rw [eq,comp] at he
    simp only [Polynomial.coe_mapRingHom,Polynomial.map_C] at he
    exact he.symm.trans (Polynomial.map_C (pb(R i)).toRingHom).symm
  unfold B
  rw [full,basis,Fin.prod_univ_castSucc]
  refine bigJFixed_product_word (fun i : Fin m => TopCat.of (ComplexPoint (K i.castSucc)))
    (fun i => A i.castSucc) (fun i => D i.castSucc) (fun i => d i.castSucc)
    (fun i => arm i.castSucc) (arm (Fin.last m) (A (Fin.last m) * D (Fin.last m)))
    (fun k e => TopCat.of (ComplexPoint (L k e))) (X A) (X D) ev ?_ even ?_ m id
  · intro e
    change ev 0 e (pm(s 0 e) (A (Fin.last m)) * pm(s 0 e) (D (Fin.last m))) = _
    rw [← map_mul,base]
  · intro k e
    have head (W : ∀ i, P(K i)) : X W (k+1) e 0 = pm(q k e) (W (e 0).castSucc) := by
      unfold X
      rw [← Fin.castSucc_zero (n := k+1),Fin.snoc_castSucc,(proj k e).1]
    have tail (W : ∀ i, P(K i)) (i : Fin (k+1)) :
        X W (k+1) e i.succ = pm(p k e) (X W k (fun j => e j.succ) i) := by
      cases i using Fin.lastCases with
      | last =>
        unfold X
        rw [Fin.succ_last,Fin.snoc_last,Fin.snoc_last,(proj k e).2.2,comp]
      | cast i =>
        unfold X
        rw [← Fin.castSucc_succ,Fin.snoc_castSucc,Fin.snoc_castSucc,(proj k e).2.1,comp]
    exact ⟨pm(p k e),pm(q k e),fun x => (bigJFixed_polynomial_pull_parity _ x).1.symm,
      (bigJFixed_polynomial_pull_parity _ _).2 _ (ha _),head A,head D,tail A,tail D,step k e⟩
end HodgeAtoms
