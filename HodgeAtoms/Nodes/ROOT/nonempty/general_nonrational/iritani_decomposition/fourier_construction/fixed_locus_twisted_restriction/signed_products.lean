module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_simultaneous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.suffix_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.signed_arm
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

/-- Signed arm operators on every suffix of a product. The two operators
at each binary split are paired over their projection squares, and the
head commutes with every correction on the entire product. -/
theorem bigJFixed_signed_products (m : ℕ) :
    let I := (Σ k : ℕ, Fin k → Fin m) ⊕ Fin (m+1)
    let u : ∀ k : ℕ, (Fin k → Fin m) → I := fun k e => Sum.inl ⟨k,e⟩
    let v : Fin (m+1) → I := Sum.inr
    ∀ (M : I → StackOver S₀)
    (G : I → FppfSliceStack S₀) (hg : ∀ i, IsSeparatedDMFiniteType (Base(G i)))
    {δ : ∀ i, (stackActionQuotientSlicePresentation Tgrp (G i)
        ((trivialCoherentAction (yonedaGrp.obj Tgrp) (G i).val).restrictGroup
          (yonedaGrp.map (𝟙 Tgrp)))).1 ⟶ (G i).val}
    (hd : ∀ i, IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) (G i) (G i)
      (trivialCoherentAction (yonedaGrp.obj Tgrp) (G i).val) (𝟙 _) (δ i))
    (ρ : ∀ i, StackOver.Hom (M i) (Base(G i)))
    (p : ∀ k (e : Fin (k+1) → Fin m), StackOver.Hom (M (u (k+1) e)) (M (u k (fun i => e i.succ))))
    (q : ∀ k (e : Fin (k+1) → Fin m), StackOver.Hom (M (u (k+1) e)) (M (v (e 0).castSucc)))
    (D : Fin (m+1) → StackInGroupoids.{0}),
    let P := fun i j => StackInGroupoids.Hom (Base(G i)).X (D j)
    ∀ (s : ∀ k e, P (u k e) (Fin.last m))
      (w : ∀ k e (j : Fin k), P (u k e) (e j).castSucc)
      (a : ∀ j, P (v j) j)
      (_ : ∀ k e, @Iso _ Pseudofunctor.StrongTrans.homCategory
        ((ρ (u (k+1) e)).left.vcomp (s (k+1) e))
        ((p k e).left.vcomp ((ρ _).left.vcomp (s k (fun i => e i.succ)))))
      (_ : ∀ k e (j : Fin k), @Iso _ Pseudofunctor.StrongTrans.homCategory
        ((ρ (u (k+1) e)).left.vcomp (w (k+1) e j.succ))
        ((p k e).left.vcomp ((ρ _).left.vcomp (w k (fun i => e i.succ) j))))
      (_ : ∀ k e, @Iso _ Pseudofunctor.StrongTrans.homCategory
        ((ρ (u (k+1) e)).left.vcomp (w (k+1) e 0))
        ((q k e).left.vcomp ((ρ _).left.vcomp (a (e 0).castSucc))))
      (n : Fin (m+1) → ℕ) (B : ∀ j, Fin (n j+1) → StackFiniteLocallyFreeModule (D j))
      (χ : ∀ j, Fin (n j+1) → ULift.{0} (Fin 1) →₀ ℤ)
      (_ : ∀ j, χ j (Fin.last (n j)) ≠ 0)
      (_ : ∀ j i z y, ((B j i).pullback z).rank y = 1),
    let Z := fun i => trivialEquivariantDMStack (G i) (hg i) 1
    let π := fun i => (trivialActionQuotientProjection Tgrp (G i) (δ i) (hd i)).left
    let f := fun i j (l : P i j) r => localizedEquivariantChowCap (Z i)
      (characterWeightEulerFactor (Z i) (PB(π i,PB(l,B j r))) 1 (χ j r))
    ∃ x : ∀ i j, P i j → (Cap(Z i))ˣ,
    (∀ i j l, ↑(x i j l) = f i j l (Fin.last (n j))) ∧
    ∀ (t : Fin (m+1) → ℕ) (d : ∀ j, Fin (n j) → ℕ),
    let o := fun i j (l : P i j) => (-1 : Cap(Z i)) ^ (t j+1) *
      (↑((x i j l) ^ (-(t j : ℤ) - 1)) : Cap(Z i)) *
      (List.ofFn fun r : Fin (n j) => f i j l r.castSucc ^ d j r).reverse.prod
    let seed := fun k e => o (u k e) _ (s k e)
    let word := fun k e j => o (u k e) _ (w k e j)
    ∃ opCap : ∀ i, Cap(Z i),
    (∀ j, opCap (v j) = o (v j) j (a j)) ∧
    (∀ k e, opCap (u k e) = seed k e * (List.ofFn (word k e)).reverse.prod) ∧
    ∀ k (e : Fin (k+1) → Fin m),
      let tail := fun i : Fin k => e i.succ
      let x := u k tail
      let c := v (e 0).castSucc
      let b := u (k+1) e
      let p₁ := p k e
      let p₂ := q k e
      let K := G x
      let hK := hg x
      let dK := δ x
      let hdK := hd x
      let ρK := ρ x
      let D' := G c
      let hD := hg c
      let dD := δ c
      let hdD := hd c
      let ρD := ρ c
      let H := G b
      let hH := hg b
      let dH := δ b
      let hdH := hd b
      let ρH := ρ b
      let f₀ := p₁
      let g₀ := p₂
      let ZH := trivialEquivariantDMStack H hH 1
      let ZK := trivialEquivariantDMStack K hK 1
      let ZD := trivialEquivariantDMStack D' hD 1
      ∃ (α : Cap(ZH) × Cap(ZK)) (β : Cap(ZH) × Cap(ZD)),
      (∀ (U : Subalgebra Λ (Cap(ZH) × Cap(ZK))) (V : Subalgebra Λ (Cap(ZH) × Cap(ZD))),
        (∀ (E : StackFiniteLocallyFreeModule (Base(H)).X) (G : StackFiniteLocallyFreeModule (Base(K)).X)
          (n : ℕ), (∀ o t, (E.pullback o).rank t = n) → (∀ o t, (G.pullback o).rank t = n) →
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ρH.left E) ≅
            stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback f₀.left
              (stackFiniteLocallyFree_pullback ρK.left G))) → ∀ k : ℕ,
          (localizedEquivariantChernCap ZH (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection Tgrp H dH hdH).left E) k,
           localizedEquivariantChernCap ZK (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection Tgrp K dK hdK).left G) k) ∈ U) →
        (∀ (E : StackFiniteLocallyFreeModule (Base(H)).X) (G : StackFiniteLocallyFreeModule (Base(D')).X)
          (n : ℕ), (∀ o t, (E.pullback o).rank t = n) → (∀ o t, (G.pullback o).rank t = n) →
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ρH.left E) ≅
            stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g₀.left
              (stackFiniteLocallyFree_pullback ρD.left G))) → ∀ k : ℕ,
          (localizedEquivariantChernCap ZH (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection Tgrp H dH hdH).left E) k,
           localizedEquivariantChernCap ZD (stackFiniteLocallyFree_pullback
              (trivialActionQuotientProjection Tgrp D' dD hdD).left G) k) ∈ V) →
        α ∈ U ∧ β ∈ V) ∧
      (∀ (A : Idx → StackFiniteLocallyFreeModule (stackActionQuotient Tgrp ZH.stack ZH.action).X) (r : Idx → ℕ), (∀ i z y, ((A i).pullback z).rank y = r i) →
        ∀ (ψ : Idx → ULift.{0} (Fin 1) →₀ ℤ) (L : List Idx),
        Commute β.1 (L.map fun i => localizedEquivariantChowCap ZH
          (characterWeightEulerFactor ZH (A i) (r i) (ψ i))).prod) ∧
      opCap b = α.1 * β.1 ∧ opCap x = α.2 ∧ opCap c = β.2 := by
  intro I u v M G hg δ hd ρ p q D P s w a cs cw ca n B χ nz rk Z π f
  choose x hx ho using fun i j (l : P i j) =>
    bigJFixed_signed_arm (B j) (χ j) (nz j) (rk j) (G i) (hg i) (hd i) l
  refine ⟨x,hx,?_⟩
  intro t d o seed word
  let opCap : ∀ i, Cap(Z i) := Sum.rec
    (fun z => seed z.1 z.2 * (List.ofFn (word z.1 z.2)).reverse.prod)
    (fun j => o (v j) j (a j))
  refine ⟨opCap,fun _ => rfl,fun _ _ => rfl,?_⟩
  intro k e tail i c b p₁ p₂ K hK dK hdK ρK D' hD dD hdD ρD H hH dH hdH ρH f₀ g₀ ZH ZK ZD
  let rest := fun j : Fin k => word (k+1) e j.succ
  refine ⟨(seed (k+1) e * (List.ofFn rest).reverse.prod,opCap i),
    (word (k+1) e 0,opCap c),?_,?_,?_,rfl,rfl⟩
  · intro U V hu hv
    constructor
    · have hs := (ho b _ (s (k+1) e) (t (Fin.last m)) (d (Fin.last m))).2 K hK hdK (s k tail)
        (x i _ (s k tail)) (hx _ _ _) ρH.left f₀.left ρK.left (cs k e) U hu
      change (seed (k+1) e * (List.ofFn rest).reverse.prod,seed k tail * (List.ofFn (word k tail)).reverse.prod) ∈ U
      refine U.mul_mem hs (show ((List.ofFn rest).reverse.prod,(List.ofFn (word k tail)).reverse.prod) ∈ U from ?_)
      rw [List.ofFn_eq_map,List.ofFn_eq_map,← List.map_reverse,← List.map_reverse]
      refine List.prod_hom_rel _ (r := fun a b => (a,b) ∈ U) U.one_mem ?_
      intro j l r hl
      exact U.mul_mem ((ho b _ (w (k+1) e j.succ) (t ((e j.succ).castSucc)) (d ((e j.succ).castSucc))).2 K hK hdK (w k tail j)
        (x i _ (w k tail j)) (hx _ _ _) ρH.left f₀.left ρK.left (cw k e j) U hu) hl
    · exact (ho b _ (w (k+1) e 0) (t ((e 0).castSucc)) (d ((e 0).castSucc))).2 D' hD hdD (a _)
        (x c _ (a _)) (hx _ _ _) ρH.left g₀.left ρD.left (ca k e) V hv
  · exact @(ho b _ (w (k+1) e 0) (t (e 0).castSucc) (d (e 0).castSucc)).1 Idx
  · change seed (k+1) e * (List.ofFn (word (k+1) e)).reverse.prod =
      seed (k+1) e * (List.ofFn rest).reverse.prod * word (k+1) e 0
    rw [List.ofFn_succ,List.reverse_cons,List.prod_append,List.prod_singleton,← mul_assoc]
end HodgeAtoms
