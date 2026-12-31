module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_cycles_rebuild
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arms_boundary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_over
public section
namespace HodgeAtoms
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Hom" => StackOver.Hom

/-- What the product theory of the arms gives over a test stack: its summands have base maps over
the ground field, and the domain boundary over its base is the sum of the boundaries of the seed
and of the arms, in any order. -/
structure Stack.BigJProductArms {C : StackOver S₀} {n : ℕ} {B : Fin n → StackOver S₀}
    {hC : IsSeparatedDMFiniteType C} {hB : ∀ j, IsSeparatedDMFiniteType (B j)}
    {A₀ : StackOver S₀} {l₀ : ℤ} {hA₀ : SmoothAlgebraicStackOfDimension A₀ l₀}
    {i₀ : StackOver.Hom C A₀}
    {E₀ : RelativePerfectObstructionTheory i₀.left hC.1 hA₀.1}
    {A : Fin n → StackOver S₀} {l : Fin n → ℤ}
    {hA : ∀ j, SmoothAlgebraicStackOfDimension (A j) (l j)}
    {i : ∀ j, StackOver.Hom (B j) (A j)}
    {E : ∀ j, RelativePerfectObstructionTheory (i j).left (hB j).1 (hA j).1}
    {ρ₁ ρ₀ : ℕ} {s₁ s₀ : Fin n → ℕ}
    {M : StackOver S₀} {hM : IsSeparatedDMFiniteType M}
    {π₀ : StackOver.Hom M C} {π : ∀ j, StackOver.Hom M (B j)}
    {U : Σ d : ℤ, rationalChowGroup M.X d}
    (th : BigJProductTheory hC hB hA₀ E₀ hA E ρ₁ ρ₀ s₁ s₀ hM π₀ π U) : Prop where
  base_over : BigJProductOver th
  boundary : ∀ {Q : StackOver S₀} (hQ : IsDeligneMumford Q.X)
    (hS : IsAlgebraicStack (schemeStack S₀)) (H : RelativeDmCotangentPresentation Q.toBase)
    {P₁ D₁ : StackOver S₀} {hP₁ : IsDeligneMumford P₁.X}
    {hD₁ : IsAlgebraicStack D₁.X} {dp : Hom P₁ M} {kp : Hom P₁ D₁}
    {Gp : RelativePerfectObstructionTheory kp.left hP₁ hD₁}
    (La : TheorySummand th.G Gp dp.left) (vc : Hom D₁ th.D) (_ : La.base = vc.left)
    (g : StackInGroupoids.Hom Q.X P₁.X) (q₁ : Hom Q D₁) (_ : q₁.left = g.vcomp kp.left)
    {P : Fin (n+2) → D[Q.X]} (r : ∀ j, P j ⟶ (H.cotangentObject hQ hS)⟦(1 : ℤ)⟧)
    (o : Fin (n+1) ≃ Fin (n+1))
    (f₀ : St Q.X ⟶ St A₀.X) (_ : f₀ ≅ (g ≫ dp.left) ≫ π₀.left ≫ i₀.left)
    (f : ∀ j, St Q.X ⟶ St (A j).X)
    (_ : ∀ j, f j ≅ (g ≫ dp.left) ≫ (π j).left ≫ (i j).left),
    bigJFixed_based_domain (Q := Q) (B := A₀) hQ hS H hA₀.1 f₀ (r (o (Fin.last n)).succ) →
    (∀ j, bigJFixed_based_domain (Q := Q) (B := A j) hQ hS H (hA j).1
      (f j) (r (o j.castSucc).succ)) →
    bigJFixed_based_domain (Q := Q) (B := th.D) hQ hS H th.hD.1
      (q₁.left ≫ vc.left) (biproduct.desc fun j : Fin (n+1) => r j.succ)

/-- The virtual class of the ordered arms comes from a product theory over the product of the
prestable bases, with base maps over the ground field and with the domain boundary of the arms. -/
theorem BigJAssembly.ArmCycles.product {m : ℕ} (B : Fin (m+1) → StackOver S₀)
    (V : ∀ j, Σ d : ℤ, rationalChowGroup (B j).X d)
    (cyc : Σ d : ℤ, rationalChowGroup
      (bigJFixedOrderedMatching (C := B (Fin.last m)) (F := baseStackL S₀)
        (fun j : Fin m => B j.castSucc) (fun _ => toBaseHomL (B (Fin.last m)))
        (fun j => toBaseHomL (B j.castSucc))).1.X d)
    (h : BigJAssembly.ArmCycles B V cyc)
    (hB : ∀ i, IsSeparatedDMFiniteType (B i))
    {A : Fin (m+1) → StackOver S₀} {t : Fin (m+1) → ℤ}
    (hA : ∀ i, SmoothAlgebraicStackOfDimension (A i) (t i))
    (f : ∀ i, StackOver.Hom (B i) (A i))
    (E : ∀ i, RelativePerfectObstructionTheory (f i).left (hB i).1 (hA i).1)
    {s₁ s₀ : Fin (m+1) → ℕ}
    (H : ∀ i, BehrendFantechiConeWitness (hB i) (hA i) (f i) (E i) (s₁ i) (s₀ i))
    (deg : ∀ i, t i + (s₀ i : ℤ) - s₁ i = (V i).1)
    (value : ∀ i, rationalChowReindex (deg i)
      (behrendFantechiVirtualClass (hB i) (hA i) (f i) (E i) (H i)) = (V i).2)
    (hX : IsSeparatedDMFiniteType (bigJFixedOrderedMatching (C := B (Fin.last m)) (F := baseStackL S₀)
        (fun j : Fin m => B j.castSucc) (fun _ => toBaseHomL (B (Fin.last m)))
        (fun j => toBaseHomL (B j.castSucc))).1) :
    let X := bigJFixedOrderedMatching (C := B (Fin.last m)) (F := baseStackL S₀)
        (fun j : Fin m => B j.castSucc) (fun _ => toBaseHomL (B (Fin.last m)))
        (fun j => toBaseHomL (B j.castSucc))
    let l := Fin.last m
    ∃ th : BigJProductTheory (hB l) (fun j : Fin m => hB j.castSucc) (hA l) (i₀ := f l) (E l)
        (fun j => hA j.castSucc) (i := fun j => f j.castSucc) (fun j => E j.castSucc) (s₁ l) (s₀ l)
        (fun j => s₁ j.castSucc) (fun j => s₀ j.castSucc) hX X.2.1 X.2.2 cyc,
      BigJProductArms th := by
  intro X l
  obtain ⟨dm,_,p,q,_,D₀,hproj,rfl,TH,hz,hs⟩ := h.rebuild B V cyc hB hA f E H deg value
  refine ⟨TH m id,?_,?_⟩
  · exact bigJFixed_product_over (fun j : Fin m => B j.castSucc) (hB l) (fun j => hB j.castSucc)
      (hA l) (f l) (E l) (fun j => hA j.castSucc) (fun j => f j.castSucc) (fun j => E j.castSucc)
      (ρ₁ := s₁ l) (ρ₀ := s₀ l)
      (s₁ := fun j => s₁ j.castSucc) (s₀ := fun j => s₀ j.castSucc) (fun k e => dm (Sum.inl ⟨k,e⟩)) D₀ p q hproj TH hz hs m id
  · intro Q hQ hS Hq P₁ D₁ hP₁ hD₁ dp kp Gp La vc hvc g q₁ hq P r o f₀ c₀ f' c hs' ha
    exact bigJFixed_arms_boundary hQ hS Hq (fun j : Fin m => B j.castSucc) (hB l)
      (fun j => hB j.castSucc) (hA l) (f l) (E l) (fun j => hA j.castSucc) (fun j => f j.castSucc)
      (fun j => E j.castSucc) (ρ₁ := s₁ l) (ρ₀ := s₀ l)
      (s₁ := fun j => s₁ j.castSucc) (s₀ := fun j => s₀ j.castSucc) (fun k e => dm (Sum.inl ⟨k,e⟩)) D₀ p q hproj TH hz hs m id
      La vc hvc g q₁ hq r o f₀ c₀ f' c hs' ha

end HodgeAtoms
