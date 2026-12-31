module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_integral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_projections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_points
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P(" X ")" => Polynomial (OrdinaryCohomologyRing (ComplexPoint X) ℂ)
local notation "θ(" X ")" => (ordinaryCohomologyParity (ComplexPoint X)).toRingEquiv.toRingHom
local notation "pb(" p ")" => ((fun {X X' : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ X') =>
  show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from
    ordinaryCohomologyPullback ℂ (complexAnalytification.map f).hom) p)
local notation "pm(" f ")" => Polynomial.mapRingHom (pb(f)).toRingHom
local notation "Laur" => LaurentPolynomial ℂ

local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
local notation "Hom" => StackOver.Hom
local notation "cmp(" f "," g ")" => @CategoryStruct.comp (Over (schemeStack _)) inferInstance _ _ _ f g

/-- On the product of all arms the smooth matching endpoint and the
factorization of every descendant integral use the same projections. -/
theorem bigJFixed_arm_evaluation_product {m : ℕ} (F : Over S)
    (K : Fin (m+1) → Over S) (a : ∀ i, K i ⟶ F)
    (L : ∀ k, (Fin k → Fin m) → Over S)
    (p : ∀ k (e : Fin (k+1) → Fin m), L (k+1) e ⟶ L k (fun i => e i.succ))
    (q : ∀ k (e : Fin (k+1) → Fin m), L (k+1) e ⟶ K (e 0).castSucc)
    (sq : ∀ k e, IsPullback (p k e).left (q k e).left
      (L k (fun i => e i.succ)).hom (K (e 0).castSucc).hom)
    (h : ∀ i, ∃ l, SmoothOfRelativeDimension l (a i).left)
    (s₀ : ∀ e, L 0 e ⟶ K (Fin.last m)) (hs₀ : ∀ e, IsIso (s₀ e).left)
    (B : Fin (m+1) → StackOver S) (M : ∀ k : ℕ, (Fin k → Fin m) → StackOver S)
    (u : ∀ k (e : Fin (k+1) → Fin m), Hom (M (k+1) e) (M k (fun i => e i.succ)))
    (v : ∀ k (e : Fin (k+1) → Fin m), Hom (M (k+1) e) (B (e 0).castSucc))
    (w : ∀ k e, (i : Fin k) → Hom (M k e) (B (e i).castSucc))
    (c : ∀ k e, Hom (M k e) (B (Fin.last m)))
    (hw : ∀ k e, w (k+1) e 0 = v k e ∧
        (∀ i : Fin k, w (k+1) e i.succ = cmp(u k e,w k (fun j => e j.succ) i)) ∧
        c (k+1) e = cmp(u k e,c k (fun j => e j.succ)))
    (f : ∀ k e, Hom (M k e) (schemeOverStack (L k e)))
    (g : ∀ i, Hom (B i) (schemeOverStack (K i)))
    (base : ∀ e V z, (pt(f 0 e,V).obj z).down.as ≫ (s₀ e).left =
      (pt(g (Fin.last m),V).obj (pt(c 0 e,V).obj z)).down.as)
    (step : ∀ k e V z, let t := (pt(f (k+1) e,V).obj z).down.as
      t ≫ (p k e).left = (pt(f k (fun i => e i.succ),V).obj (pt(u k e,V).obj z)).down.as ∧
      t ≫ (q k e).left = (pt(g (e 0).castSucc,V).obj (pt(v k e,V).obj z)).down.as) :
    let W : ∀ i, Hom (M m id) (B i) :=
      Fin.lastCases (motive := fun i => Hom (M m id) (B i)) (c m id) (w m id)
    ∃ R : ∀ i, L m id ⟶ K i,
    let endpoint := schemePowerLift F (m+1) (fun i => R i ≫ a i)
    (∃ l, SmoothOfRelativeDimension l endpoint.left) ∧
    (∀ V z i, (pt(f m id,V).obj z).down.as ≫ (R i).left =
      (pt(g i,V).obj (pt(W i,V).obj z)).down.as) ∧
    (∀ (b : ∀ i, Hom (B i) (schemeOverStack F)) (β : Hom (M m id) (schemeOverStack (schemePower F (m+1)))),
    (∀ i V z, (pt(g i,V).obj z).down.as ≫ (a i).left = (pt(b i,V).obj z).down.as) →
    (∀ V z i, (pt(β,V).obj z).down.as ≫ WidePullback.π (fun _ : Fin (m+1) => F.hom) i =
      (pt(b i,V).obj (pt(W i,V).obj z)).down.as) →
    ∀ V z, (pt(f m id,V).obj z).down.as ≫ endpoint.left = (pt(β,V).obj z).down.as) ∧
    ∀ (A : ∀ i, P(K i)) (d : Fin (m+1) → ℕ)
    (_ : ∀ i, (A i).map θ(K i) = (-1 : ℂ)^d i • A i)
    (arm : ∀ i, P(K i) → Laur) (ev : ∀ k e, P(L k e) → Laur)
    (_ : ∀ e x, ev 0 e (pm(s₀ e) x) = arm (Fin.last m) x)
    (_ : ∀ k e x, ev k e (x.map θ(L k e)) = ev k e x)
    (_ : ∀ k e x y, ev (k+1) e (pm(p k e) x * pm(q k e) y) =
      ev k (fun j => e j.succ) x * arm (e 0).castSucc y),
    let B := fun i => pm(R i) (A i)
    let π := fun i => (Over.homMk (WidePullback.π (fun _ : Fin (m+1) => F.hom) i)
      (WidePullback.π_arrow _ _) : schemePower F (m+1) ⟶ F)
    (∀ i, (B i).map θ(L m id) = (-1 : ℂ)^d i • B i) ∧
    ∀ φ : Fin (m+1) → OrdinaryCohomologyRing (ComplexPoint F) ℂ,
      ev m id ((List.ofFn B).prod * (List.ofFn fun i =>
        Polynomial.C (pb(endpoint) (pb(π i) (φ i)))).reverse.prod) =
        ∏ i, arm i (A i * Polynomial.C (pb(a i) (φ i))) := by
  intro W
  choose l hl using h
  obtain ⟨r,s,hs,proj,smooth⟩ := bigJFixed_product_projections F
    (fun i : Fin m => K i.castSucc) (fun i => a i.castSucc) (fun i => l i.castSucc)
    (fun i => hl i.castSucc) _ (a (Fin.last m)) _ (hl _) L s₀ hs₀ p q sq
  let R := Fin.snoc (α := fun i => L m id ⟶ K i) (r m id) (s m id)
  have pts := bigJFixed_product_points F K a L p q r s proj B M u v w c hw f g
    (fun e V z => by rw [hs]; exact base e V z) step
  refine ⟨R,?_,pts.1,pts.2,?_⟩
  · have eq : (fun i => R i ≫ a i) = Fin.snoc (α := fun _ : Fin (m+1) => L m id ⟶ F)
        (fun i => r m id i ≫ a i.castSucc) (s m id ≫ a (Fin.last m)) := by
      funext i
      cases i using Fin.lastCases <;> simp only [R,Fin.snoc_last,Fin.snoc_castSucc]
    rw [eq]
    exact ⟨_,smooth m id⟩
  · intro A d ha arm ev init even mult
    exact bigJFixed_product_integral F K a L p q r s proj A d ha arm ev
      (fun e x => by rw [hs]; exact init e x) even mult
end HodgeAtoms
