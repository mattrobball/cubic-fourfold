module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slot_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slot_glue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.closed_test
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public section
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
/-- A split chart from checking admissibility of the orders only at
rational objects, and realizing each constant order on the chart. -/
theorem bigJFixed_rational_chart {B Z : StackInGroupoids.{0}}
    (q : StackInGroupoids.Hom B Z) {U X : Scheme.{0}}
    (p : StackInGroupoids.Hom (schemeStack U) Z)
    (π : X ⟶ U) {m : ℕ} (s : Fin m → (U ⟶ X))
    (hs : ∀ i, s i ≫ π = 𝟙 U) (hc : ∀ i, IsClosedImmersion (s i))
    (hd : ∀ x : U, Function.Injective fun i => s i x)
    {I : Type} [Fintype I] [Nonempty I] (ρ : I ↪ Equiv.Perm (Fin m)) :
    let S := Spec (.of ℂ)
    let W := StackInGroupoids.twoFiberProduct q p
    ∀ (str : StackInGroupoids.Hom W (schemeStack S)),
    let D : StackOver S := ⟨W,str⟩
    ∀ (A : SmoothAtlas W.toSchPseudofunctor) [LocallyOfFiniteType (D.atlasStr A)],
    let C := fun b : Scheme.{0}ᵒᵖ =>
      CategoricalPullback (q.app ⟨b⟩).toFunctor (p.app ⟨b⟩).toFunctor
    let base : ∀ b, C b → (b.unop ⟶ U) := fun (b : Scheme.{0}ᵒᵖ) (x : C b) =>
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b x.snd
    ∀ (t : ∀ b, C b → Fin m → (b.unop ⟶ X)),
    (∀ b x i, t b x i ≫ π = base b x) →
    (∀ x : C (op S), D.str x = 𝟙 S → ∃ a, ∀ i,
      t (op S) x i (IsLocalRing.closedPoint ℂ) =
        s (ρ a i) (base (op S) x (IsLocalRing.closedPoint ℂ))) →
    (∀ a, ∃ x, base (op U) x = 𝟙 U ∧ ∀ z i, t (op U) x i z = s (ρ a i) z) →
    (∀ b (x y : C b), Nonempty (x ⟶ y) → ∀ (z : b.unop) i, t b x i z = t b y i z) →
    (∀ b (x y : C b), base b x = base b y →
      (∀ (z : b.unop) i, t b x i z = t b y i z) → Nonempty (x ≅ y)) →
    (∀ b (x : C b), Subsingleton (x ⟶ x)) →
    (∀ {b b' : Scheme.{0}ᵒᵖ} (v : b ⟶ b') (x : C b) (z : b'.unop) i,
      t b' ((TauCeti.Stack.twoFiberProduct.map.{1, 0} q p v).obj x) i z =
        t b x i (v.unop z)) →
    ∃ R : SpaceRep q p,
      Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 U)) ≅ Over.mk R.toBase) := by
  intro S W str D A _ C base t ht test const inv complete thin res
  refine bigJFixed_slot_chart q p π s hs hc hd ρ t ht ?_
    (bigJFixed_slot_glue q p s ρ t const inv res) inv complete thin res
  let P := fun (V : Scheme.{0}) (x : C (op V)) =>
    ⋃ a : I, ⋂ i, (t (op V) x i) ⁻¹' Set.range (s (ρ a i))
  have iff (V : Scheme.{0}) (x : C (op V)) (z : V) :
      z ∈ P V x ↔ ∃ a, ∀ i, t (op V) x i z = s (ρ a i) (base (op V) x z) := by
    simp only [P,Set.mem_iUnion,Set.mem_iInter,Set.mem_preimage]
    apply exists_congr
    intro a
    apply forall_congr'
    intro i
    refine ⟨?_, fun e => ⟨_,e.symm⟩⟩
    rintro ⟨y,hy⟩
    have ey : y = base (op V) x z := by
      calc
        y = (s (ρ a i) ≫ π) y := by rw [hs]; rfl
        _ = (t (op V) x i ≫ π) z := by rw [Scheme.Hom.comp_apply,hy,Scheme.Hom.comp_apply]
        _ = base (op V) x z := by rw [ht]
    exact hy.symm.trans (congrArg (fun w => s (ρ a i) w) ey)
  intro b x z
  apply (iff b.unop x z).mp
  refine bigJFixed_closed_test D A P ?_ ?_ ?_ ?_ b.unop x z
  · intro V y
    exact isClosed_iUnion_of_finite fun a => isClosed_iInter fun i =>
      (s (ρ a i)).isClosedEmbedding.isClosed_range.preimage (t (op V) y i).continuous
  · intro V y w e
    ext r
    simp only [P,Set.mem_iUnion,Set.mem_iInter,Set.mem_preimage,inv (op V) y w ⟨e.hom⟩]
  · intro V T f y
    ext r
    change r ∈ P T ((TauCeti.Stack.twoFiberProduct.map q p f.op).obj y) ↔ f r ∈ P V y
    simp only [P,Set.mem_iUnion,Set.mem_iInter,Set.mem_preimage,res]
    rfl
  · intro y hy
    exact (iff S y _).mpr (test y hy)
end HodgeAtoms
