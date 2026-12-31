module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordering_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slot_permutation
import StacksFrontier.AlgebraicGeometry.GroupScheme.Examples.Constant
import StacksFrontier.AlgebraicGeometry.FiniteEtaleColimits.SplitLocal

public section
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u


/-- Classify the split ordering chart using only the geometric slots.
The admissible permutations may be restricted to those realizing a
single key. The resulting labels are natural even on nonreduced tests. -/
theorem bigJFixed_slot_chart {B Z : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom B Z) {U X : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) Z)
    (π : X ⟶ U) {m : ℕ} (s : Fin m → (U ⟶ X))
    (hs : ∀ i, s i ≫ π = 𝟙 U) (hc : ∀ i, IsClosedImmersion (s i))
    (hd : ∀ x : U, Function.Injective fun i => s i x)
    {I : Type} [Fintype I] [Nonempty I] (ρ : I ↪ Equiv.Perm (Fin m)) :
    let C := fun b : Scheme.{u}ᵒᵖ =>
      CategoricalPullback (q.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor
    let base : ∀ b, C b → (b.unop ⟶ U) := fun (b : Scheme.{u}ᵒᵖ) (x : C b) =>
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b x.snd
    ∀ (t : ∀ b, C b → Fin m → (b.unop ⟶ X)),
    (∀ b x i, t b x i ≫ π = base b x) →
    (∀ b x (z : b.unop), ∃ a, ∀ i, t b x i z = s (ρ a i) (base b x z)) →
    (∀ b (g : b.unop ⟶ U) (σ : LocallyConstant b.unop I),
      ∃ x, base b x = g ∧ ∀ (z : b.unop) i, t b x i z = s (ρ (σ z) i) (g z)) →
    (∀ b (x y : C b), Nonempty (x ⟶ y) → ∀ (z : b.unop) i, t b x i z = t b y i z) →
    (∀ b (x y : C b), base b x = base b y →
      (∀ (z : b.unop) i, t b x i z = t b y i z) → Nonempty (x ≅ y)) →
    (∀ b (x : C b), Subsingleton (x ⟶ x)) →
    (∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') (x : C b) (z : b'.unop) i,
      t b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q p v).obj x) i z =
        t b x i (v.unop z)) →
    ∃ R : SpaceRep q p,
      Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 U)) ≅ Over.mk R.toBase) := by
  intro C base t ht point onto inv complete thin res
  have labels (b) (x : C b) : ∃ σ : LocallyConstant b.unop I,
      ∀ (z : b.unop) i, t b x i z = s (ρ (σ z) i) (base b x z) := by
    choose a ha using point b x
    obtain ⟨τ,hτ,_⟩ := bigJFixed_slot_permutation π (base b x) s (t b x) hs (ht b x) hc hd
      (fun z i j h => (ρ (a z)).injective (hd _ ((ha z i).symm.trans (h.trans (ha z j)))))
      (fun z i => ⟨_,base b x z,(ha z i).symm⟩)
    refine ⟨τ.map (Function.invFun ρ),fun z i => ?_⟩
    have eq : τ z = ρ (a z) := Equiv.ext fun j => hd _ ((hτ z j).symm.trans (ha z j))
    change _ = s (ρ (Function.invFun ρ (τ z)) i) _
    rw [eq,Function.leftInverse_invFun ρ.injective]
    exact ha z i
  choose label hl using labels
  refine bigJFixed_ordering_chart_of_fintype q p I label ?_ ?_ ?_ thin ?_
  · intro b g σ
    obtain ⟨x,rfl,h⟩ := onto b g σ
    exact ⟨x,rfl,LocallyConstant.ext fun z => ρ.injective
      (Equiv.ext fun i => hd _ ((hl b x z i).symm.trans (h z i)))⟩
  · rintro b x y ⟨f⟩
    have eq : base b x = base b y := Pseudofunctor.ofPresheaf.eq_of_hom f.snd
    refine LocallyConstant.ext fun z => ρ.injective (Equiv.ext fun i => hd (base b y z) ?_)
    change s (ρ (label b x z) i) _ = s (ρ (label b y z) i) _
    rw [← eq,← hl,inv b x y ⟨f⟩,eq,hl]
  · intro b x y e h
    apply complete b x y e
    intro z i
    change base b x = base b y at e
    rw [hl,hl,e,h]
  · intro b b' v x
    let y := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q p v).obj x
    have eq : base b' y = v.unop ≫ base b x := rfl
    refine LocallyConstant.ext fun z => ρ.injective (Equiv.ext fun i => hd (base b' y z) ?_)
    change s (ρ (label b' y z) i) _ = s (ρ (label b x (v.unop z)) i) _
    rw [← hl,eq,Scheme.Hom.comp_apply,← hl]
    exact res v x z i
end HodgeAtoms
