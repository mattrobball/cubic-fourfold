module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.signed_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_operators
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.match_euler_inv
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

/-- The signed arm factors on the cut in marking order pair with the
seed and reversed product on the arm stack. -/
theorem bigJFixed_signed_cut {m : ℕ}
    (F G : FppfSliceStack (Spec (CommRingCat.of ℂ)))
    (hF : IsSeparatedDMFiniteType (OnBase F)) (hG : IsSeparatedDMFiniteType (OnBase G))
    {a : _} (ha : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) a)
    {b : _} (hb : IsTorsorQuotientCoconeEvaluation (𝟙 T) G G
      (trivialCoherentAction (yonedaGrp.obj T) G.val) (𝟙 _) b)
    (p : StackInGroupoids.Hom (OnBase F).X (OnBase G).X)
    (n : Fin (m+1) → ℕ)
    (N : ∀ j, Fin (n j+1) → StackFiniteLocallyFreeModule (OnBase G).X)
    (χ : ∀ j, Fin (n j+1) → ULift.{0} (Fin 1) →₀ ℤ)
    (nz : ∀ j, χ j (Fin.last (n j)) ≠ 0)
    (rk : ∀ j i z t, ((N j i).pullback z).rank t = 1) :
    let X := trivialEquivariantDMStack F hF 1
    let Y := trivialEquivariantDMStack G hG 1
    let π := (trivialActionQuotientProjection T F a ha).left
    let π' := (trivialActionQuotientProjection T G b hb).left
    let f := fun j i => localizedEquivariantChowCap X
      (characterWeightEulerFactor X (PB(π,PB(p,N j i))) 1 (χ j i))
    let g := fun j i => localizedEquivariantChowCap Y
      (characterWeightEulerFactor Y (PB(π',N j i)) 1 (χ j i))
    ∃ x : Fin (m+1) → (Cap X)ˣ, (∀ j, ↑(x j) = f j (Fin.last (n j))) ∧
    ∀ y : Fin (m+1) → (Cap Y)ˣ, (∀ j, ↑(y j) = g j (Fin.last (n j))) →
    ∀ (t : Fin (m+1) → ℕ) (k : ∀ j, Fin (n j) → ℕ),
    let left := fun j => (-1 : Cap X) ^ (t j+1) * (↑(x j ^ (-(t j : ℤ) - 1)) : Cap X) *
      (List.ofFn fun i : Fin (n j) => f j i.castSucc ^ k j i).reverse.prod
    let right := fun j => (-1 : Cap Y) ^ (t j+1) * (↑(y j ^ (-(t j : ℤ) - 1)) : Cap Y) *
      (List.ofFn fun i : Fin (n j) => g j i.castSucc ^ k j i).reverse.prod
    ∀ {P Q : StackInGroupoids.{0}} (u : StackInGroupoids.Hom P (OnBase F).X)
      (v : StackInGroupoids.Hom P Q) (w : StackInGroupoids.Hom Q (OnBase G).X),
    (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp p) (v.vcomp w)) →
    ∀ A : Subalgebra Λ (Cap X × Cap Y),
      (∀ (E : StackFiniteLocallyFreeModule (OnBase F).X) (M : StackFiniteLocallyFreeModule (OnBase G).X)
        (d : ℕ), (∀ o z, (E.pullback o).rank z = d) → (∀ o z, (M.pullback o).rank z = d) →
        (stackFiniteLocallyFree_toEtale (PB(u,E)) ≅ stackFiniteLocallyFree_toEtale (PB(v,PB(w,M)))) →
        ∀ j, (localizedEquivariantChernCap X (PB(π,E)) j, localizedEquivariantChernCap Y (PB(π',M)) j) ∈ A) →
      ((List.ofFn left).prod, right (Fin.last m) *
        (List.ofFn fun i : Fin m => right i.castSucc).reverse.prod) ∈ A := by
  intro X Y π π' f g
  have hp := fun j i => stackFiniteLocallyFree_pullback_rank p (N j i) 1 (rk j i)
  have units (j) : ∃ x : (Cap X)ˣ, ↑x = f j (Fin.last (n j)) := by
    obtain ⟨x,_,hx,_⟩ := bigJFixed_match_euler_inv F G hF hG ha hb
      (PB(p,N j (Fin.last (n j)))) (N j (Fin.last (n j))) 1 _ (nz j)
      (hp j _) (rk j _) ⊤ (fun _ _ => trivial)
    exact ⟨x,hx⟩
  choose x hx using units
  refine ⟨x,hx,?_⟩
  intro y hy t k left right P Q u v w cell A hA
  have pair (j) : (left j,right j) ∈ A := by
    refine bigJFixed_signed_pair F G hF hG ha hb (fun i => PB(p,N j i)) (N j) (χ j) (nz j)
      (hp j) (rk j) A ?_ _ _ (hx j) (hy j) (t j) (k j)
    intro i l
    obtain ⟨e⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso u p (v.vcomp w) cell (N j i)
    exact hA _ _ 1 (hp j i) (rk j i) (stackFiniteLocallyFree_toEtaleIso_of_carrierIso
      (e ≪≫ (stackFiniteLocallyFree_pullbackCompIso v w (N j i)).symm)) l
  obtain ⟨D,hD,_,eu,sign,_⟩ := bigJFixed_cut_operators X
  have mem (j) : left j ∈ D := by
    have hr := fun i => stackFiniteLocallyFree_pullback_rank π _ 1 (hp j i)
    refine D.mul_mem (sign _ _ (hr _) _ (x j) (hx j) (t j)) ?_
    apply D.list_prod_mem
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hz)
    exact D.pow_mem (eu _ _ (hr i.castSucc) (χ j i.castSucc)) _
  have rev : (List.ofFn left).reverse.prod = (List.ofFn left).prod := by
    apply (List.reverse_perm _).prod_eq'
    apply List.Pairwise.imp_of_mem (R := fun _ _ => True) _ (List.pairwise_of_forall fun _ _ => trivial)
    intro a b ha hb _
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp ha)
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hb)
    exact (Commute.all (⟨_,mem i⟩ : D) (⟨_,mem j⟩ : D)).map D.subtype
  have hr : (List.ofFn right).reverse.prod = right (Fin.last m) *
      (List.ofFn fun i : Fin m => right i.castSucc).reverse.prod := by
    rw [List.ofFn_succ',List.concat_eq_append,List.reverse_append,List.reverse_singleton,List.prod_append,List.prod_singleton]
  rw [← rev,← hr,List.ofFn_eq_map,List.ofFn_eq_map,← List.map_reverse,← List.map_reverse]
  refine List.prod_hom_rel _ (r := fun a b => (a,b) ∈ A) A.one_mem ?_
  intro i a b h
  exact A.mul_mem (pair i) h
end HodgeAtoms
