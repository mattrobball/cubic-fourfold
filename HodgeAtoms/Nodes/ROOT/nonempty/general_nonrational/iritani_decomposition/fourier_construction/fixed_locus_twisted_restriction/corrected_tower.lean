module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_tower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_correction
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans IsMulCommutative
namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack
set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap" X:max => Module.End Λ (LocalizedEquivariantChow X)
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "PB(" p "," B ")" => stackFiniteLocallyFree_pullback p B
local notation "Laur" => LaurentPolynomial ℂ
local notation "Idx" => (Fin 1 →₀ ℤ)
local notation "Wts(" A ")" => Idx → StackFiniteLocallyFreeModule (OnBase A).X
set_option cleanup.letToHave false in
/-- Build the descendant tower with the common Euler correction and
transport both ordered cap words along the projections of the cut. -/
theorem correctedTower (r : Request) (tup : r.T) {m h : ℕ} {I : Type} (hn : r.n = m+1)
    (F G : FppfSliceStack (Spec (CommRingCat.of ℂ)))
    (hF : IsSeparatedDMFiniteType (OnBase F)) (hG : IsSeparatedDMFiniteType (OnBase G))
    {a : _} (ha : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) a)
    {b : _} (hb : IsTorsorQuotientCoconeEvaluation (𝟙 T) G G
      (trivialCoherentAction (yonedaGrp.obj T) G.val) (𝟙 _) b)
    (p : StackInGroupoids.Hom (OnBase F).X (OnBase G).X)
    (H : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hH : IsSeparatedDMFiniteType (OnBase H))
    {c : _} (hc : IsTorsorQuotientCoconeEvaluation (𝟙 T) H H
      (trivialCoherentAction (yonedaGrp.obj T) H.val) (𝟙 _) c)
    (q : StackInGroupoids.Hom (OnBase F).X (OnBase H).X)
    (ι₀ : Fin (m+1) ↪ Fin r.s) (σ : Fin h → Fin r.s) :
    let slots := fun i => Finset.univ.filter fun a => σ a = i
    let ord := fun i => (slots i).orderEmbOfFin rfl
    let n := fun j => (slots (ι₀ j)).card
    let free := (Finset.univ.map ι₀)ᶜ
    ∀ (N : ∀ j, Fin (n j+1) → StackFiniteLocallyFreeModule (OnBase G).X)
    (χ : ∀ j, Fin (n j+1) → ULift.{0} (Fin 1) →₀ ℤ)
    (_ : ∀ j, χ j (Fin.last (n j)) ≠ 0)
    (_ : ∀ j i z t, ((N j i).pullback z).rank t = 1)
    (B : Fin (m+1) → I → StackFiniteLocallyFreeModule (OnBase H).X) (d : I → ℕ)
    (_ : ∀ i j z t, ((B i j).pullback z).rank t = d j)
    (D : Fin (r.s+1) → StackFiniteLocallyFreeModule (OnBase H).X)
    (_ : ∀ i z t, ((D i).pullback z).rank t = 1)
    (L : List I) (ξ : I → ULift.{0} (Fin 1) →₀ ℤ),
    let X := trivialEquivariantDMStack F hF 1
    let Y := trivialEquivariantDMStack G hG 1
    let π : StackInGroupoids.Hom (stackActionQuotient T X.stack X.action).X (OnBase F).X := (trivialActionQuotientProjection T F a ha).left
    let π' : StackInGroupoids.Hom (stackActionQuotient T Y.stack Y.action).X (OnBase G).X := (trivialActionQuotientProjection T G b hb).left
    let f := fun j i => localizedEquivariantChowCap X
      (characterWeightEulerFactor X (PB(π,PB(p,N j i))) 1 (χ j i))
    let g := fun j i => localizedEquivariantChowCap Y
      (characterWeightEulerFactor Y (PB(π',N j i)) 1 (χ j i))
    let Z := trivialEquivariantDMStack H hH 1
    let π₀ : StackInGroupoids.Hom (stackActionQuotient T Z.stack Z.action).X (OnBase H).X := (trivialActionQuotientProjection T H c hc).left
    let ψ := fun i => localizedEquivariantChernCap X (PB(π,PB(q,D i))) 1
    let ψ₀ := fun i => localizedEquivariantChernCap Z (PB(π₀,D i)) 1
    let node := fun i => localizedEquivariantChowCap X (L.map fun j =>
      characterWeightEulerFactor X (PB(π,PB(q,B i j))) (d j) (ξ j)).prod
    let node₀ := fun i => localizedEquivariantChowCap Z (L.map fun j =>
      characterWeightEulerFactor Z (PB(π₀,B i j)) (d j) (ξ j)).prod
    let E := Function.extend ι₀ node (fun _ => 1)
    r.free = free →
    ∀ (B₁ B₀ : Wts(G)) (C₁ C₀ : Wts(H)) (r₁ r₀ s₁ s₀ : Idx → ℕ)
    (_ : ∀ i x t, ((B₁ i).pullback x).rank t = r₁ i)
    (_ : ∀ i x t, ((B₀ i).pullback x).rank t = r₀ i)
    (_ : ∀ i x t, ((C₁ i).pullback x).rank t = s₁ i)
    (_ : ∀ i x t, ((C₀ i).pullback x).rank t = s₀ i)
    (support : List Idx) (_ : 0 ∉ support)
    (_ : ∀ i ∉ support, r₁ i = 0) (_ : ∀ i ∉ support, r₀ i = 0)
    (_ : ∀ i ∉ support, s₁ i = 0) (_ : ∀ i ∉ support, s₀ i = 0),
    let pk := fun (B : Wts(G)) i => PB(p,B i)
    let pd := fun (C : Wts(H)) i => PB(q,C i)
    let weight := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let eu := fun (l : List Idx) (B : Wts(F)) (r : Idx → ℕ) =>
      (l.map fun i => localizedEquivariantChowCap X
        (characterWeightEulerFactor X (PB(π,B i)) (r i) (weight i))).prod
    let W₁ := fun i => stackFiniteLocallyFree_biprod (pk B₁ i) (pd C₁ i)
    let W₀ := fun i => stackFiniteLocallyFree_biprod (pk B₀ i) (pd C₀ i)
    (∀ i x t, ((W₁ i).pullback x).rank t = r₁ i + s₁ i) ∧
    (∀ i x t, ((W₀ i).pullback x).rank t = r₀ i + s₀ i) ∧
    ∃ (nil : ∀ i, IsNilpotent (ψ i)) (units : Fin r.s → (Cap X)ˣ) (mark : Fin h → Cap X),
    (∀ i, E (ι₀ i) = node i) ∧
    (∀ i, ↑(units (ι₀ i)) = f i (Fin.last (n i))) ∧
    (∀ i j, mark (ord (ι₀ i) j) = f i j.castSucc) ∧
    ∀ y : Fin (m+1) → (Cap Y)ˣ, (∀ j, ↑(y j) = g j (Fin.last (n j))) →
    ∀ dim : ℤ, ∃ z : rationalChowGroup (OnBase F).X dim →+ LocalizedEquivariantChow X,
    (∀ (l : List Idx), l.Nodup → 0 ∉ l → support ⊆ l → ∀ V,
    let y := localizedHomogeneousChowClass X dim (trivialEquivariantChowLift 1 F hF ha dim V)
    eu l W₀ (r₀+s₀) (z V) = eu l W₁ (r₁+s₁) y ∧
    (eu l (pk B₀) r₀ * eu l (pd C₀) s₀) (z V) = (eu l (pk B₁) r₁ * eu l (pd C₁) s₁) y) ∧
    ∀ (k : Fin h → ℕ) (inv : ℕ) (V : rationalChowGroup (OnBase F).X dim)
      (scalar : LocalizedEquivariantChow X →+ Laur),
    let marked := (List.ofFn fun a => if σ a ∈ free then (1 : Cap X) else mark a ^ k a).prod
    let test := ((-1 : ℂ)^inv) • (scalar.comp marked.toAddMonoidHom)
    let tower : Tower r := ⟨F,hF,dim,V,ψ,E,units,fun i _ => nil i.castSucc,z,test⟩
    ∀ {ν : Type} [Fintype ν] (deg : ν → ℕ) (metric : ν → ν → Laur)
    (arm : (Fin r.s → ℕ) → Fin (m+1) → ν → Laur)
    (occupied : (Fin r.s → ℕ) → Fin (m+1) → ν → Laur)
    (leg : Fin r.s → ℕ → ν → Laur) (last : ν → Laur)
    (corr : (Fin r.s → ℕ) → (Fin (r.s+1) → ν) → Laur)
    (_ : ∀ t l r, occupied t l r = (-1 : Laur)^(t (ι₀ l)+1) *
      ∑ i, (-1 : Laur)^deg i * metric i r * arm t l i)
    (value : (Fin r.s → ℕ) → (Fin (m+1) → ν) → Laur)
    (_ : ∀ t (w : Fin (m+1) → ν),
      (∏ i ∈ free, if t i = r.k₀ i then (1 : Laur) else 0) * value t w =
      ∑ v : Fin (r.s+1) → ν, (∏ l, metric (w l) (v (ι₀ l).castSucc)) *
        (∏ i ∈ (Finset.univ.map ι₀)ᶜ, leg i (t i) (v i.castSucc)) *
        last (v (Fin.last r.s)) * corr t v)
    (_ : ∀ t, r.ev tup t = ((-1 : ℂ)^inv) • ∑ v : Fin (r.s+1) → ν,
        (∏ l, occupied t l (v (ι₀ l).castSucc)) *
        (∏ i ∈ (Finset.univ.map ι₀)ᶜ, leg i (t i) (v i.castSucc)) *
        last (v (Fin.last r.s)) * corr t v),
    (∀ t : Fin r.s → ℕ,
    let exp := Fin.snoc (α := fun _ => ℕ) t r.j
    let b₀ := fun i => (-1 : Cap X) ^ (t (ι₀ i)+1) * (↑(units (ι₀ i) ^ (-(t (ι₀ i) : ℤ) - 1)) : Cap X)
    let left := fun i => b₀ i * (List.ofFn fun r : Fin (n i) =>
      mark (ord (ι₀ i) r) ^ k (ord (ι₀ i) r)).reverse.prod
    let right := fun i => (-1 : Cap Y) ^ (t (ι₀ i)+1) * (↑(y i ^ (-(t (ι₀ i) : ℤ) - 1)) : Cap Y) *
      (List.ofFn fun r : Fin (n i) => g i r.castSucc ^ k (ord (ι₀ i) r)).reverse.prod
    let β := (List.ofFn node).prod * (List.ofFn fun i => ψ i ^ exp i).prod
    let β₀ := (List.ofFn node₀).prod * (List.ofFn fun i => ψ₀ i ^ exp i).prod
    ((∀ l, Commute β (eu l (pk B₀) r₀) ∧ Commute β (eu l (pk B₁) r₁)) ∧
    (∀ {P Q : StackInGroupoids.{0}} (u : StackInGroupoids.Hom P (OnBase F).X)
      (v : StackInGroupoids.Hom P Q) (w : StackInGroupoids.Hom Q (OnBase G).X),
    (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp p) (v.vcomp w)) →
    ∀ A : Subalgebra Λ (Cap X × Cap Y),
      (∀ (E : StackFiniteLocallyFreeModule (OnBase F).X) (M : StackFiniteLocallyFreeModule (OnBase G).X)
        (d : ℕ), (∀ o z, (E.pullback o).rank z = d) → (∀ o z, (M.pullback o).rank z = d) →
        (stackFiniteLocallyFree_toEtale (PB(u,E)) ≅ stackFiniteLocallyFree_toEtale (PB(v,PB(w,M)))) →
        ∀ j, (localizedEquivariantChernCap X (PB(π,E)) j, localizedEquivariantChernCap Y (PB(π',M)) j) ∈ A) →
      ((List.ofFn left).prod, right (Fin.last m) *
        (List.ofFn fun i : Fin m => right i.castSucc).reverse.prod) ∈ A) ∧
    ∀ {P Q : StackInGroupoids.{0}} (u : StackInGroupoids.Hom P (OnBase F).X)
      (v : StackInGroupoids.Hom P Q) (w : StackInGroupoids.Hom Q (OnBase H).X),
    (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp q) (v.vcomp w)) →
    ∀ A : Subalgebra Λ (Cap X × Cap Z),
      (∀ (E : StackFiniteLocallyFreeModule (OnBase F).X) (M : StackFiniteLocallyFreeModule (OnBase H).X)
        (d : ℕ), (∀ o z, (E.pullback o).rank z = d) → (∀ o z, (M.pullback o).rank z = d) →
        (stackFiniteLocallyFree_toEtale (PB(u,E)) ≅ stackFiniteLocallyFree_toEtale (PB(v,PB(w,M)))) →
        ∀ j, (localizedEquivariantChernCap X (PB(π,E)) j, localizedEquivariantChernCap Z (PB(π₀,M)) j) ∈ A) →
      (β,β₀) ∈ A) →
    PowerInputs (n := m) (ι₀.trans Fin.castSuccEmb) deg
      (scalar ((List.ofFn left).prod (β (z V))))
      (fun i a => (-1 : Laur)^(t (ι₀ i)+1) * arm t i a) (value t)) →
    TupleInputs tower (r.ev tup) := by
  intro slots ord n free N χ nz rk B d hB D hD L ξ X Y π π' f g Z π₀ ψ ψ₀ node node₀ E hf
  have data :=
    bigJFixed_tower_operators F G hF hG ha hb p H hH hc q ι₀ σ N χ nz rk B d hB D hD L ξ
  intro B₁ B₀ C₁ C₀ r₁ r₀ s₁ s₀ hb₁ hb₀ hc₁ hc₀ support hs hr₁ hr₀ hs₁ hs₀ pk pd weight eu W₁ W₀
  have correction := bigJFixed_cut_correction F hF ha G H p q B₁ B₀ C₁ C₀ r₁ r₀ s₁ s₀
    hb₁ hb₀ hc₁ hc₀ support hs hr₁ hr₀ hs₁ hs₀
  refine ⟨correction.2.1,correction.2.2.1,?_⟩
  let units := data.2.2.choose
  let mark := data.2.2.choose_spec.choose
  have marks := data.2.2.choose_spec.choose_spec
  have ops := marks.2.2
  refine Exists.intro data.1 (Exists.intro units (Exists.intro mark ?_))
  refine ⟨?_,?_,?_,?_⟩
  · with_reducible_and_instances exact data.2.1
  · with_reducible_and_instances exact marks.1
  · with_reducible_and_instances exact marks.2.1
  intro y hy dim
  let z := (correction.2.2.2 dim).choose
  have hz := (correction.2.2.2 dim).choose_spec
  refine ⟨z,hz,?_⟩
  intro k inv V scalar marked test tower ν inst deg metric arm occupied leg last corr
    hocc value hv raw power
  refine positiveTower r tup hn F hF ι₀ σ ψ node E data.1 units mark hf k inv dim V z scalar
    deg metric arm occupied leg last corr hocc value hv raw ?_
  intro t exp b₀ left β
  have h := ops y hy t k r.j
  refine ⟨⟨?_,?_⟩,power t ⟨?_,?_⟩⟩
  · with_reducible_and_instances exact h.1
  · with_reducible_and_instances exact h.2.1
  · with_reducible_and_instances exact correction.1 β h.2.2.1
  · with_reducible_and_instances exact h.2.2.2
end HodgeAtoms.BigJAssembly
