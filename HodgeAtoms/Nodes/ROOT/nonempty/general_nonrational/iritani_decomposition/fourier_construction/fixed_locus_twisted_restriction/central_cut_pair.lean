module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_pair
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap" X:max => Module.End Λ (LocalizedEquivariantChow X)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "PB(" p "," B ")" => stackFiniteLocallyFree_pullback p B

/-- Pull the node and cotangent bundles across a projection square.
Their ordered factors pair and commute with every quotient correction. -/
theorem bigJFixed_central_cut_pair {m s : ℕ} {I : Type}
    (X Z : AffineEquivariantDMStack ℂ 1) {F H : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom (stackActionQuotient T X.stack X.action).X F)
    (π₀ : StackInGroupoids.Hom (stackActionQuotient T Z.stack Z.action).X H)
    (q : StackInGroupoids.Hom F H)
    (B : Fin (m+1) → I → StackFiniteLocallyFreeModule H) (d : I → ℕ)
    (hB : ∀ i j z t, ((B i j).pullback z).rank t = d j)
    (D : Fin (s+1) → StackFiniteLocallyFreeModule H)
    (hD : ∀ i z t, ((D i).pullback z).rank t = 1)
    (L : List I) (ξ : I → ULift.{0} (Fin 1) →₀ ℤ) (exp : Fin (s+1) → ℕ) :
    let ψ := fun i => localizedEquivariantChernCap X (PB(π,PB(q,D i))) 1
    let ψ₀ := fun i => localizedEquivariantChernCap Z (PB(π₀,D i)) 1
    let node := fun i => localizedEquivariantChowCap X (L.map fun j =>
      characterWeightEulerFactor X (PB(π,PB(q,B i j))) (d j) (ξ j)).prod
    let node₀ := fun i => localizedEquivariantChowCap Z (L.map fun j =>
      characterWeightEulerFactor Z (PB(π₀,B i j)) (d j) (ξ j)).prod
    let β := (List.ofFn node).prod * (List.ofFn fun i => ψ i ^ exp i).prod
    let β₀ := (List.ofFn node₀).prod * (List.ofFn fun i => ψ₀ i ^ exp i).prod
    (∀ {J : Type} (V : J → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X)
      (r : J → ℕ) (_ : ∀ i z t, ((V i).pullback z).rank t = r i) (char₀ : J → ULift.{0} (Fin 1) →₀ ℤ)
      (l : List J), Commute β (l.map fun i => localizedEquivariantChowCap X
        (characterWeightEulerFactor X (V i) (r i) (char₀ i))).prod) ∧
    ∀ {P Q : StackInGroupoids.{0}} (u : StackInGroupoids.Hom P F)
      (v : StackInGroupoids.Hom P Q) (w : StackInGroupoids.Hom Q H),
    (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp q) (v.vcomp w)) →
    ∀ A : Subalgebra Λ (Cap X × Cap Z),
      (∀ (E : StackFiniteLocallyFreeModule F) (M : StackFiniteLocallyFreeModule H)
        (d : ℕ), (∀ o z, (E.pullback o).rank z = d) → (∀ o z, (M.pullback o).rank z = d) →
        (stackFiniteLocallyFree_toEtale (PB(u,E)) ≅ stackFiniteLocallyFree_toEtale (PB(v,PB(w,M)))) →
        ∀ j, (localizedEquivariantChernCap X (PB(π,E)) j, localizedEquivariantChernCap Z (PB(π₀,M)) j) ∈ A) →
      (β,β₀) ∈ A := by
  intro ψ ψ₀ node node₀ β β₀
  have hr := fun i => stackFiniteLocallyFree_pullback_rank q _ 1 (hD i)
  have hb' := fun i j => stackFiniteLocallyFree_pullback_rank q _ _ (hB i j)
  have hψ := fun i => stackFiniteLocallyFree_pullback_rank π _ _ (hr i)
  have hn := fun i j => stackFiniteLocallyFree_pullback_rank π _ _ (hb' i j)
  have centre := bigJFixed_central_pair X Z (fun i j => PB(π,PB(q,B i j))) (fun i j => PB(π₀,B i j)) d
    hn (fun i => PB(π,PB(q,D i))) (fun i => PB(π₀,D i)) hψ L ξ exp
  refine ⟨centre.2,?_⟩
  · intro P Q u v w cell A hA
    have matchB (M : StackFiniteLocallyFreeModule H) (r : ℕ) (h : ∀ z t, (M.pullback z).rank t = r) :
        ∀ j, (localizedEquivariantChernCap X (PB(π,PB(q,M))) j, localizedEquivariantChernCap Z (PB(π₀,M)) j) ∈ A := by
      obtain ⟨e⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso u q (v.vcomp w) cell M
      exact hA _ M r (stackFiniteLocallyFree_pullback_rank q M r h) h
        (stackFiniteLocallyFree_toEtaleIso_of_carrierIso (e ≪≫ (stackFiniteLocallyFree_pullbackCompIso v w M).symm))
    exact centre.1 A (fun i j => matchB _ _ (hB i j)) (fun i => matchB _ _ (hD i) 1)
end HodgeAtoms
