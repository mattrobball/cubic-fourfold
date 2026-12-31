module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_positive.api
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans IsMulCommutative
namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack
set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap" X:max => Module.End Λ (LocalizedEquivariantChow X)
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "Laur" => LaurentPolynomial ℂ
set_option cleanup.letToHave false in
/-- Build the positive tower and reduce its tuple identity to the two
evaluation formulas on the product and the centre. -/
theorem positiveTower (r : Request) (tup : r.T) {m h : ℕ} (hn : r.n = m+1)
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (ι₀ : Fin (m+1) ↪ Fin r.s) (σ : Fin h → Fin r.s) :
    let slots := fun i => Finset.univ.filter fun a => σ a = i
    let ord := fun i => (slots i).orderEmbOfFin rfl
    let n := fun j => (slots (ι₀ j)).card
    let free := (Finset.univ.map ι₀)ᶜ
    let X := trivialEquivariantDMStack F hF 1
    ∀ (ψ : Fin (r.s+1) → Cap X) (node : Fin (m+1) → Cap X) (E : Fin r.s → Cap X)
      (nil : ∀ i, IsNilpotent (ψ i)) (units : Fin r.s → (Cap X)ˣ) (mark : Fin h → Cap X),
    r.free = free →
    ∀ (k : Fin h → ℕ) (inv : ℕ) (dim : ℤ) (V : rationalChowGroup (OnBase F).X dim)
      (z : rationalChowGroup (OnBase F).X dim →+ LocalizedEquivariantChow X)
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
        last (v (Fin.last r.s)) * corr t v) ,
    (∀ t : Fin r.s → ℕ,
    let exp := Fin.snoc (α := fun _ => ℕ) t r.j
    let b₀ := fun i => (-1 : Cap X) ^ (t (ι₀ i)+1) * (↑(units (ι₀ i) ^ (-(t (ι₀ i) : ℤ) - 1)) : Cap X)
    let left := fun i => b₀ i * (List.ofFn fun r : Fin (n i) =>
      mark (ord (ι₀ i) r) ^ k (ord (ι₀ i) r)).reverse.prod
    let β := (List.ofFn node).prod * (List.ofFn fun i => ψ i ^ exp i).prod
    (β = (List.ofFn fun i => E (ι₀ i)).prod * (List.ofFn fun i => ψ i ^ exp i).prod ∧
    (∃ A : Submonoid (Cap X), IsMulCommutative A ∧
      (∀ a, (if σ a ∈ free then (1 : Cap X) else mark a ^ k a) ∈ A) ∧
      (∀ i, b₀ i ∈ A) ∧ (∀ i, E (ι₀ i) ∈ A) ∧ (List.ofFn fun i => ψ i ^ exp i).prod ∈ A)) ∧
    PowerInputs (n := m) (ι₀.trans Fin.castSuccEmb) deg
      (scalar ((List.ofFn left).prod (β (z V))))
      (fun i a => (-1 : Laur)^(t (ι₀ i)+1) * arm t i a) (value t)) →
    TupleInputs tower (r.ev tup) := by
  intro slots ord n free X ψ node E nil units mark hf k inv dim V z scalar marked test tower ν inst deg metric arm occupied leg last corr
    hocc value hv raw power
  let front := fun t : Fin r.s → ℕ =>
    let b₀ := fun i => (-1 : Cap X) ^ (t (ι₀ i)+1) * (↑(units (ι₀ i) ^ (-(t (ι₀ i) : ℤ) - 1)) : Cap X)
    let left := fun i => b₀ i * (List.ofFn fun j : Fin (n i) =>
      mark (ord (ι₀ i) j) ^ k (ord (ι₀ i) j)).reverse.prod
    let exp := Fin.snoc (α := fun _ => ℕ) t r.j
    let β := (List.ofFn node).prod * (List.ofFn fun i => ψ i ^ exp i).prod
    scalar ((List.ofFn left).prod (β (z V)))
  refine (tupleInputs_iff tower (r.ev tup)).2 ?_
  intro s Goal useIt
  refine @useIt m hn ν inst ι₀ inv deg metric arm occupied leg last corr hocc front value ?_ ?_
    h σ k mark hf scalar ?_ ?_ raw
  · rw [hf]; exact hv
  · exact fun t => (power t).2
  · change ∀ x, test x = ((-1 : ℂ)^inv) • scalar
      ((List.ofFn fun a => if σ a ∈ r.free then (1 : Cap X) else mark a ^ k a).prod x)
    rw [hf]
    exact fun _ => rfl
  · intro t b₀' p'
    have eq := (power t).1.1
    obtain ⟨A,hA,ca,cb,ce,cp⟩ := (power t).1.2
    refine ⟨A,hA,?_,cb,ce,cp,?_⟩
    · change ∀ a, (if σ a ∈ r.free then (1 : Cap X) else mark a ^ k a) ∈ A
      rw [hf]
      exact ca
    · exact congrArg (fun β : Cap X => scalar (((List.ofFn fun i => b₀' i *
        (List.ofFn fun j : Fin (n i) => mark (ord (ι₀ i) j) ^ k (ord (ι₀ i) j)).reverse.prod).prod)
          (β (z V)))) eq
end HodgeAtoms.BigJAssembly
