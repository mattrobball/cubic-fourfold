module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marking_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.signed_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.match_euler_inv
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.pullback_chernClass_isNilpotent
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_surj.main
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_cut_pair
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans IsMulCommutative
namespace HodgeAtoms
open Stack
set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap" X:max => Module.End Λ (LocalizedEquivariantChow X)
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "PB(" p "," B ")" => stackFiniteLocallyFree_pullback p B

set_option cleanup.letToHave false in
/-- Assemble the operators on the cut, with the marked word in the
original order, the signed factors on the product side, and the node
and cotangent powers on the central side. -/
theorem bigJFixed_tower_operators {m s h : ℕ} {I : Type}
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
    (ι₀ : Fin (m+1) ↪ Fin s) (σ : Fin h → Fin s) :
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
    (D : Fin (s+1) → StackFiniteLocallyFreeModule (OnBase H).X)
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
    (∀ i, IsNilpotent (ψ i)) ∧ (∀ i, E (ι₀ i) = node i) ∧
    ∃ (units : Fin s → (Cap X)ˣ) (mark : Fin h → Cap X),
    (∀ i, ↑(units (ι₀ i)) = f i (Fin.last (n i))) ∧
    (∀ i j, mark (ord (ι₀ i) j) = f i j.castSucc) ∧
    ∀ y : Fin (m+1) → (Cap Y)ˣ, (∀ j, ↑(y j) = g j (Fin.last (n j))) →
    ∀ (t : Fin s → ℕ) (k : Fin h → ℕ) (j : ℕ),
    let exp := Fin.snoc (α := fun _ => ℕ) t j
    let b₀ := fun i => (-1 : Cap X) ^ (t (ι₀ i)+1) * (↑(units (ι₀ i) ^ (-(t (ι₀ i) : ℤ) - 1)) : Cap X)
    let left := fun i => b₀ i * (List.ofFn fun r : Fin (n i) =>
      mark (ord (ι₀ i) r) ^ k (ord (ι₀ i) r)).reverse.prod
    let right := fun i => (-1 : Cap Y) ^ (t (ι₀ i)+1) * (↑(y i ^ (-(t (ι₀ i) : ℤ) - 1)) : Cap Y) *
      (List.ofFn fun r : Fin (n i) => g i r.castSucc ^ k (ord (ι₀ i) r)).reverse.prod
    let β := (List.ofFn node).prod * (List.ofFn fun i => ψ i ^ exp i).prod
    let β₀ := (List.ofFn node₀).prod * (List.ofFn fun i => ψ₀ i ^ exp i).prod
    β = (List.ofFn fun i => E (ι₀ i)).prod * (List.ofFn fun i => ψ i ^ exp i).prod ∧
    (∃ A : Submonoid (Cap X), IsMulCommutative A ∧
      (∀ a, (if σ a ∈ free then (1 : Cap X) else mark a ^ k a) ∈ A) ∧
      (∀ i, b₀ i ∈ A) ∧ (∀ i, E (ι₀ i) ∈ A) ∧ (List.ofFn fun i => ψ i ^ exp i).prod ∈ A) ∧
    (∀ {J : Type} (V : J → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
      (r : J → ℕ) (_ : ∀ i z t, ((V i).pullback z).rank t = r i) (char₀ : J → ULift.{0} (Fin 1) →₀ ℤ)
      (l : List J), Commute β (l.map fun i => localizedEquivariantChowCap X
        (characterWeightEulerFactor X (V i) (r i) (char₀ i))).prod) ∧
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
      (β,β₀) ∈ A := by
  classical
  intro slots ord n free N χ nz rk B d hB D hD L ξ X Y π π' f g Z π₀ ψ ψ₀ node node₀ E
  have he (i) : E (ι₀ i) = node i := ι₀.injective.extend_apply _ _ i
  have hr := fun i => stackFiniteLocallyFree_pullback_rank q _ 1 (hD i)
  refine ⟨fun i => pullback_chernClass_isNilpotent F hF ha _ 1 (hr i) 1 le_rfl
    (fun Y hY n => projProductHyperplanePullbackSurj_holds Y hY n),he,?_⟩
  obtain ⟨x,hx,paired⟩ := bigJFixed_signed_cut F G hF hG ha hb p n N χ nz rk
  obtain ⟨units,mark,hu,hm,blocks⟩ := bigJFixed_marking_order ι₀ σ f x
  refine ⟨units,mark,fun i => (congrArg Units.val (hu i)).trans (hx i),hm,?_⟩
  intro y hy t k j exp b₀ left right β β₀
  have hb' := fun i j => stackFiniteLocallyFree_pullback_rank q _ _ (hB i j)
  have hψ := fun i => stackFiniteLocallyFree_pullback_rank π _ _ (hr i)
  have hn := fun i j => stackFiniteLocallyFree_pullback_rank π _ _ (hb' i j)
  have centre := bigJFixed_central_cut_pair X Z π π₀ q B d hB D hD L ξ exp
  refine ⟨by simp only [β,he],?_,centre.1,?_,centre.2⟩
  · obtain ⟨A,hA,chern,eu,sign,prod⟩ := bigJFixed_cut_operators X
    have rk' := fun i j => stackFiniteLocallyFree_pullback_rank π _ 1
      (stackFiniteLocallyFree_pullback_rank p _ 1 (rk i j))
    obtain ⟨ca,cb⟩ := (blocks t k).2 A (fun i j => eu _ _ (rk' i j) (χ i j))
      (fun i => sign _ 1 (rk' i (Fin.last (n i))) _ (x i) (hx i) _)
    refine ⟨A,hA,ca,cb,fun i => by rw [he]; exact prod _ d (hn i) ξ L,?_⟩
    apply A.list_prod_mem
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact A.pow_mem (chern _ 1 (hψ i) 1) _
  · rw [show left = _ from (blocks t k).1]
    exact paired y hy (fun i => t (ι₀ i)) (fun i a => k (ord (ι₀ i) a))
end HodgeAtoms
