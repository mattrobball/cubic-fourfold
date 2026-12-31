module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_product_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.suffix_base_slices
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
public noncomputable section
open CategoryTheory
open scoped MonObj
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology
open HodgeAtoms.Stack Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct
namespace HodgeAtoms
open QRR
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
set_option quotPrecheck false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)

local notation "Idx" => (Fin 1 →₀ ℤ)
local notation "Wts(" A ")" => Idx → StackFiniteLocallyFreeModule (Base(A)).X
local notation "PB(" π "," B ")" => stackFiniteLocallyFree_pullback π B

set_option cleanup.letToHave false

local notation "θ(" X ")" => (ordinaryCohomologyParity X).toRingEquiv.toRingHom
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

local notation "P(" X ")" => Polynomial (OrdinaryCohomologyRing (ComplexPoint X) ℂ)
local notation "pb(" p ")" => ((fun {X X' : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ X') =>
  show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from
    ordinaryCohomologyPullback ℂ (complexAnalytification.map f).hom) p)
local notation "pm(" f ")" => Polynomial.mapRingHom (pb(f)).toRingHom
local notation "Hom" => StackOver.Hom
local notation "cmp(" f "," g ")" => @CategoryStruct.comp (Over (schemeStack S₀)) inferInstance _ _ _ f g

attribute [local instance] smallEtaleHasDerivedCategory

/-- Read the signed product integral in the ordering of the matching
tower. Each individual evaluation is on the original arm and the same
choice of signs and inverse powers is used at the product. -/
theorem bigJFixed_signed_factors {m : ℕ} {I : Type*}
    (u : ∀ k : ℕ, (Fin k → Fin m) → I) (v : Fin (m+1) → I)
    (Z : I → AffineEquivariantDMStack ℂ 1) (P : I → Fin (m+1) → Type*)
    (last : ∀ k e, P (u k e) (Fin.last m))
    (line : ∀ k (e : Fin k → Fin m) j, P (u k e) (e j).castSucc)
    (armMap : ∀ j, P (v j) j)
    (n : Fin (m+1) → ℕ) (f : ∀ i j, P i j → Fin (n j+1) → Cap(Z i))
    (K : Fin (m+1) → Over S₀) (F L : Over S₀)
    (a : ∀ i, K i ⟶ F) (R : ∀ i, L ⟶ K i) (endpoint : L ⟶ schemePower F (m+1))
    (valA : ∀ i, Cap(Z (v i)) → P(K i) → Laur)
    (valT : Cap(Z (u m id)) → P(L) → Laur) :
    (∃ x : ∀ i j, P i j → (Cap(Z i))ˣ,
    (∀ i j l, ↑(x i j l) = f i j l (Fin.last (n j))) ∧
    ∀ (t : Fin (m+1) → ℕ) (d : ∀ j, Fin (n j) → ℕ),
    let o := fun i j (l : P i j) => (-1 : Cap(Z i)) ^ (t j+1) *
      (↑((x i j l) ^ (-(t j : ℤ) - 1)) : Cap(Z i)) *
      (List.ofFn fun r : Fin (n j) => f i j l r.castSucc ^ d j r).reverse.prod
    let start := fun k e => o (u k e) _ (last k e)
    let word := fun k e j => o (u k e) _ (line k e j)
    ∃ opCap : ∀ i, Cap(Z i),
    (∀ j, opCap (v j) = o (v j) j (armMap j)) ∧
    (∀ k e, opCap (u k e) = start k e * (List.ofFn (word k e)).reverse.prod) ∧
    let integral := fun i => valA i (opCap (v i))
    (∀ i P Q, integral i (P+Q) = integral i P + integral i Q) ∧
    (∀ i P, integral i (P.map θ(ComplexPoint (K i))) = integral i P) ∧
    ∀ (A : ∀ i, P(K i)) (d : Fin (m+1) → ℕ),
    (∀ i, (A i).map θ(ComplexPoint (K i)) = (-1 : ℂ)^d i • A i) →
    let B := fun i => pm(R i) (A i)
    let π := fun i => (Over.homMk (WidePullback.π (fun _ : Fin (m+1) => F.hom) i)
      (WidePullback.π_arrow _ _) : schemePower F (m+1) ⟶ F)
    (∀ i, (B i).map θ(ComplexPoint L) = (-1 : ℂ)^d i • B i) ∧
    ∀ φ : Fin (m+1) → OrdinaryCohomologyRing (ComplexPoint F) ℂ,
      valT (opCap (u m id)) ((List.ofFn B).prod * (List.ofFn fun i =>
        Polynomial.C (pb(endpoint) (pb(π i) (φ i)))).reverse.prod) =
        ∏ i, integral i (A i * Polynomial.C (pb(a i) (φ i)))) →
    let proj : ∀ j, P (u m id) j :=
      Fin.lastCases (motive := fun j => P (u m id) j) (last m id) (line m id)
    ∃ y : Fin (m+1) → (Cap(Z (u m id)))ˣ,
    (∀ j, ↑(y j) = f (u m id) j (proj j) (Fin.last (n j))) ∧
    ∀ (A : ∀ i, P(K i)) (q : Fin (m+1) → ℕ),
    (∀ i, (A i).map θ(ComplexPoint (K i)) = (-1 : ℂ)^q i • A i) →
    let B := fun i => pm(R i) (A i)
    let π := fun i => (Over.homMk (WidePullback.π (fun _ : Fin (m+1) => F.hom) i)
      (WidePullback.π_arrow _ _) : schemePower F (m+1) ⟶ F)
    (∀ i, (B i).map θ(ComplexPoint L) = (-1 : ℂ)^q i • B i) ∧
    ∀ {J : Type} (φ : J → OrdinaryCohomologyRing (ComplexPoint F) ℂ)
      (t : Fin (m+1) → ℕ) (d : ∀ j, Fin (n j) → ℕ) (table : Fin (m+1) → J → Laur),
    let φK := fun i j => Polynomial.C (pb(a i) (φ j))
    let φL := fun i j => Polynomial.C (pb(endpoint) (pb(π i) (φ j)))
    (∀ i (z : (Cap(Z (v i)))ˣ), ↑z = f (v i) i (armMap i) (Fin.last (n i)) →
      let h := (-1 : Cap(Z (v i))) ^ (t i+1) * (↑(z ^ (-(t i : ℤ) - 1)) : Cap(Z (v i))) *
        (List.ofFn fun r : Fin (n i) => f (v i) i (armMap i) r.castSucc ^ d i r).reverse.prod
      ∀ j, valA i h (A i * φK i j) = (-1 : Laur)^(t i+1) * table i j) →
    let right := fun i => (-1 : Cap(Z (u m id))) ^ (t i+1) *
      (↑(y i ^ (-(t i : ℤ) - 1)) : Cap(Z (u m id))) *
      (List.ofFn fun r : Fin (n i) => f (u m id) i (proj i) r.castSucc ^ d i r).reverse.prod
    let op := right (Fin.last m) * (List.ofFn fun i : Fin m => right i.castSucc).reverse.prod
    ∃ arm : ∀ i, P(K i) → Laur,
    (∀ i x y, arm i (x+y) = arm i x + arm i y) ∧
    (∀ i x, arm i (x.map θ(ComplexPoint (K i))) = arm i x) ∧
    (∀ e : Fin (m+1) → J,
      valT op ((List.ofFn B).prod * (List.ofFn fun i => φL i (e i)).reverse.prod) =
        ∏ i, arm i (A i * φK i (e i))) ∧
    ∀ i j, arm i (A i * φK i j) = (-1 : Laur)^(t i+1) * table i j := by
  rintro ⟨x,hx,prod⟩ proj
  let y := fun i => x (u m id) i (proj i)
  refine ⟨y,fun i => hx _ _ _,?_⟩
  intro A q hA B π
  obtain ⟨_,_,_,_,_,par⟩ := prod (fun _ => 0) (fun _ _ => 0)
  refine ⟨(par A q hA).1,?_⟩
  intro J φ t d table φK φL he right op
  obtain ⟨ops,ha,ht,add,inv,eq⟩ := prod t d
  refine ⟨fun i => valA i (ops (v i)),add,inv,?_,?_⟩
  · intro e
    have h : ops (u m id) = op := by
      rw [ht]
      simp only [op,right,y,proj,Fin.lastCases_last,Fin.lastCases_castSucc,id_eq]
    rw [← h]
    exact (eq A q hA).2 (fun i => φ (e i))
  · intro i j
    change valA i (ops (v i)) (A i * φK i j) = _
    rw [ha i]
    exact he i _ (hx _ _ _) j
end HodgeAtoms
