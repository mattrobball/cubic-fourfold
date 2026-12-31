module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.signed_pair
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.factor_commute
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.three_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.flag_comm
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap" X:max => Module.End Λ (LocalizedEquivariantChow X)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "PB(" f "," E ")" => stackFiniteLocallyFree_pullback f E
local notation "Idx" => (Fin 1 →₀ ℤ)

set_option cleanup.letToHave false in
/-- Every projection to a marked arm supplies an invertible flag Euler
operator. The resulting signed word commutes with Euler corrections
and pairs with the corresponding word across a projection square. -/
theorem bigJFixed_signed_arm {m : ℕ} {D : StackInGroupoids.{0}}
    (B : Fin (m+1) → StackFiniteLocallyFreeModule D)
    (χ : Fin (m+1) → ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ (Fin.last m) ≠ 0)
    (hB : ∀ i x, ∀ t : x.base, ((B i).pullback x).rank t = 1)
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (Base(F)))
    {a : _} (ha : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) a)
    (p : StackInGroupoids.Hom (Base(F)).X D) :
    let X := trivialEquivariantDMStack F hF 1
    let π : StackInGroupoids.Hom (stackActionQuotient T X.stack X.action).X (Base(F)).X := (trivialActionQuotientProjection T F a ha).left
    let V : Fin (m+1) → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X := fun i => PB(π,PB(p,B i))
    let f := fun i => localizedEquivariantChowCap X (characterWeightEulerFactor X (V i) 1 (χ i))
    ∃ x : (Cap X)ˣ, ↑x = f (Fin.last m) ∧
    ∀ (t : ℕ) (k : Fin m → ℕ),
    let op := (-1 : Cap X) ^ (t+1) * (↑(x ^ (-(t : ℤ) - 1)) : Cap X) *
      (List.ofFn fun i : Fin m => f i.castSucc ^ k i).reverse.prod
    (∀ {I : Type} (A : I → StackFiniteLocallyFreeModule (stackActionQuotient T X.stack X.action).X) (r : I → ℕ),
      (∀ i z y, ((A i).pullback z).rank y = r i) → ∀ (ψ : I → ULift.{0} (Fin 1) →₀ ℤ) (L : List I),
      Commute op (L.map fun i => localizedEquivariantChowCap X
        (characterWeightEulerFactor X (A i) (r i) (ψ i))).prod) ∧
    ∀ (G : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hG : IsSeparatedDMFiniteType (Base(G)))
      {b : _} (hb : IsTorsorQuotientCoconeEvaluation (𝟙 T) G G
        (trivialCoherentAction (yonedaGrp.obj T) G.val) (𝟙 _) b)
      (q : StackInGroupoids.Hom (Base(G)).X D),
    let Y := trivialEquivariantDMStack G hG 1
    let π' := (trivialActionQuotientProjection T G b hb).left
    let W := fun i => PB(π',PB(q,B i))
    let g := fun i => localizedEquivariantChowCap Y (characterWeightEulerFactor Y (W i) 1 (χ i))
    ∀ (y : (Cap Y)ˣ), ↑y = g (Fin.last m) →
    ∀ {P Q : StackInGroupoids.{0}} (u : StackInGroupoids.Hom P (Base(F)).X)
      (v : StackInGroupoids.Hom P Q) (w : StackInGroupoids.Hom Q (Base(G)).X),
    (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp p) (v.vcomp (w.vcomp q))) →
    ∀ A : Subalgebra Λ (Cap X × Cap Y),
      (∀ (E : StackFiniteLocallyFreeModule (Base(F)).X) (M : StackFiniteLocallyFreeModule (Base(G)).X)
        (n : ℕ), (∀ o z, (E.pullback o).rank z = n) → (∀ o z, (M.pullback o).rank z = n) →
        (stackFiniteLocallyFree_toEtale (PB(u,E)) ≅ stackFiniteLocallyFree_toEtale (PB(v,PB(w,M)))) →
        ∀ j, (localizedEquivariantChernCap X (PB(π,E)) j, localizedEquivariantChernCap Y (PB(π',M)) j) ∈ A) →
      (op, (-1 : Cap Y) ^ (t+1) * (↑(y ^ (-(t : ℤ) - 1)) : Cap Y) *
        (List.ofFn fun i : Fin m => g i.castSucc ^ k i).reverse.prod) ∈ A := by
  intro X π V f
  have hp := fun i => stackFiniteLocallyFree_pullback_rank p (B i) 1 (hB i)
  obtain ⟨x,_,hx,_,_⟩ := bigJFixed_match_euler_inv F F hF hF ha ha
    (PB(p,B (Fin.last m))) (PB(p,B (Fin.last m))) 1 _ hχ (hp _) (hp _) ⊤ (fun _ _ => trivial)
  refine ⟨x,hx,?_⟩
  intro t k op
  constructor
  · exact bigJFixed_flag_comm X V (fun i => stackFiniteLocallyFree_pullback_rank π _ 1 (hp i))
      χ x hx t k
  · intro G hG b hb q Y π' W g y hy P Q u v w cell A hA
    have hq := fun i => stackFiniteLocallyFree_pullback_rank q (B i) 1 (hB i)
    refine bigJFixed_signed_pair F G hF hG ha hb (fun i => PB(p,B i)) (fun i => PB(q,B i))
      χ hχ hp hq A ?_ x y hx hy t k
    intro i j
    exact hA _ _ 1 (hp i) (hq i) (bigJFixed_three_pullbacks u p v w q cell (B i)).some j
end HodgeAtoms
