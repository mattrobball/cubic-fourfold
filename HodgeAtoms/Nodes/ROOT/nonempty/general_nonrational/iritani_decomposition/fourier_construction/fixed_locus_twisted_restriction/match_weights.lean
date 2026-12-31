module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.match_euler_inv
public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

universe u
variable {k : Type u} [Field k] {r : ℕ}
set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators r)
local notation "Cap" X:max => Module.End Λ (LocalizedEquivariantChow X)
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- A common list of nonzero weights gives matching Euler products
and matching inverse products, with no commutativity required. -/
theorem bigJFixed_match_weights
    (F G : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (OnBase F)) (hG : IsSeparatedDMFiniteType (OnBase G))
    {a : _} (ha : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) a)
    {b : _} (hb : IsTorsorQuotientCoconeEvaluation (𝟙 T) G G
      (trivialCoherentAction (yonedaGrp.obj T) G.val) (𝟙 _) b)
    (B : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
    (C : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase G).X)
    (d : (Fin r →₀ ℤ) → ℕ)
    (hB : ∀ i x, ∀ t : x.base, ((B i).pullback x).rank t = d i)
    (hC : ∀ i x, ∀ t : x.base, ((C i).pullback x).rank t = d i) :
    let X := trivialEquivariantDMStack F hF r
    let Y := trivialEquivariantDMStack G hG r
    let V := fun i => stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T F a ha).left (B i)
    let W := fun i => stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T G b hb).left (C i)
    let χ := fun i : Fin r →₀ ℤ =>
      Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{u} (Fin r)) (-i)
    ∀ (A : Subalgebra Λ (Cap X × Cap Y)) (L : List (Fin r →₀ ℤ)), 0 ∉ L →
      (∀ i ∈ L, ∀ j ≤ d i,
        (localizedEquivariantChernCap X (V i) j, localizedEquivariantChernCap Y (W i) j) ∈ A) →
      ∃ (x : (Cap X)ˣ) (y : (Cap Y)ˣ),
        ↑x = (L.map fun i => localizedEquivariantChowCap X
          (characterWeightEulerFactor X (V i) (d i) (χ i))).prod ∧
        ↑y = (L.map fun i => localizedEquivariantChowCap Y
          (characterWeightEulerFactor Y (W i) (d i) (χ i))).prod ∧
        (↑x, ↑y) ∈ A ∧ (↑x⁻¹, ↑y⁻¹) ∈ A := by
  intro X Y V W χ A L
  induction L with
  | nil =>
    intro _ _
    exact ⟨1,1,rfl,rfl,A.one_mem,A.one_mem⟩
  | cons i L ih =>
    intro hn h
    have hi := h i List.mem_cons_self
    have ne : χ i ≠ 0 := fun hz =>
      hn (List.mem_cons.mpr (.inl (neg_eq_zero.mp (Finsupp.embDomain_eq_zero.mp hz)).symm))
    obtain ⟨x,y,hx,hy,inv⟩ := bigJFixed_match_euler_inv F G hF hG ha hb (B i) (C i) (d i)
      (χ i) ne (hB i) (hC i) A hi
    have mem : ((x : Cap X), (y : Cap Y)) ∈ A := by
      rw [hx,hy]
      exact bigJFixed_match_euler X Y (V i) (W i) (d i) (χ i) A hi
    obtain ⟨z,w,hz,hw,hm,hmi⟩ := ih (fun h₀ => hn (List.mem_cons_of_mem i h₀))
      (fun j hj => h j (List.mem_cons_of_mem i hj))
    refine ⟨x*z,y*w,?_,?_,A.mul_mem mem hm,?_⟩
    · rw [Units.val_mul,hx,hz,List.map_cons,List.prod_cons]
    · rw [Units.val_mul,hy,hw,List.map_cons,List.prod_cons]
    · rw [mul_inv_rev,mul_inv_rev]
      exact A.mul_mem hmi inv

end HodgeAtoms
