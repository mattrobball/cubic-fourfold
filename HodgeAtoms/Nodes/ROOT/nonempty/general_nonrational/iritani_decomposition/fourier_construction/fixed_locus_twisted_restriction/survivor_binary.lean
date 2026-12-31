module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_binary_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_character
import HodgeAtoms.Nodes.«def».chow.torus_character_line.action.api
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections


local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "h[" T "]" => schemeStack T
local notation "π(" a "," q ")" => pulledCurves a q
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

local notation "Ground" => Spec (CommRingCat.of ℂ)
open scoped TensorProduct
attribute [local instance] BigJFixedMarkedChart.alg
local notation "cm(" x ")" => CoGrothendieck.map x
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

attribute [local instance] smallEtaleHasDerivedCategory
open CategoryTheory.Bicategory CategoryTheory.Pretriangulated

/-- Combine the fixed central scalar and the arm character on the smoothing line. -/
theorem bigJFixed_survivor_binary {D Q B₁ B₂ : StackInGroupoids.{0}}
    {p : St[Q] ⟶ St[D]} {x₁ : St[Q] ⟶ St[B₁]} {x₂ : St[Q] ⟶ St[B₂]}
    {a₁ : St[D] ⟶ St[B₁]} {a₂ : St[D] ⟶ St[B₂]}
    (e₁ : x₁ ≅ p ≫ a₁) (e₂ : x₂ ≅ p ≫ a₂)
    (η : p ≅ p) (η₁ : x₁ ≅ x₁) (η₂ : x₂ ≅ x₂)
    (he₁ : e₁ ≪≫ whiskerRightIso η a₁ = η₁ ≪≫ e₁)
    (he₂ : e₂ ≪≫ whiskerRightIso η a₂ = η₂ ≪≫ e₂)
    {Y₁ Y₂ : SchPseudofunctor.{0}} (b₁ : St[B₁] ⟶ Y₁) (b₂ : St[B₂] ⟶ Y₂)
    {hG : IsGroupoidValued Y₁} {hS : Y₁.IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued Y₂} {hS' : Y₂.IsStack Scheme.fppfTopology}
    (L₀ : StackFiniteLocallyFreeModule ⟨Y₁,hG,hS⟩)
    (M₀ : StackFiniteLocallyFreeModule ⟨Y₂,hG',hS'⟩)
    {S₀ : Scheme.{0}} (f₀ : StackInGroupoids.Hom Q (schemeStack (splitTorusOver S₀ (ULift.{0} (Fin 1))).X.left))
    (κ : Fin 1 →₀ ℤ)
    (hs₁ : ∀ R : CommRingCat.{0}, ∀ x : St[Q].obj ⟨op (Spec R)⟩,
      BigJFixedLoopScalar x₁ η₁ b₁ L₀ (Spec R) x 1)
    (hs₂ : ∀ R : CommRingCat.{0}, ∀ x : St[Q].obj ⟨op (Spec R)⟩,
      BigJFixedLoopScalar x₂ η₂ b₂ M₀ (Spec R) x
        ((Scheme.Γ.map ((f₀.app ⟨op (Spec R)⟩).toFunctor.obj x).down.as.op)
          (splitTorusMonomial S₀ κ))) :
    ∀ (R : CommRingCat.{0}) (t : St[schemeStack (Spec R)] ⟶ St[Q]),
      let T := Spec R
      let β := whiskerLeftIso t η.symm
      let d := t.vcomp p
      let ω := (CoGrothendieck.ι D.toSchPseudofunctor T).map
        ((β.hom.as.app ⟨op T⟩).toNatTrans.app ⟨⟨𝟙 T⟩⟩)
      let Z := (CoGrothendieck.map d).obj (CoGrothendieck.mk T ⟨⟨𝟙 T⟩⟩)
      let z := ((t.vcomp f₀).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩
      ∃ r₁ r₂ : Γ(T, ⊤),
        (∀ s : L₀.carrier.val.obj (op (cm(a₁ ≫ b₁).obj Z)),
          L₀.carrier.val.map (cm(a₁ ≫ b₁).map ω).op s = gammaSmul' L₀ r₁ s) ∧
        (∀ s : M₀.carrier.val.obj (op (cm(a₂ ≫ b₂).obj Z)),
          M₀.carrier.val.map (cm(a₂ ≫ b₂).map ω).op s = gammaSmul' M₀ r₂ s) ∧
        r₁ * r₂ = (Scheme.Γ.map z.down.as.op) (splitTorusMonomial S₀ ⇑κ) := by
  refine bigJFixed_loop_binary_scalar e₁ e₂ η η₁ η₂ he₁ he₂ b₁ b₂ L₀ M₀ f₀
    (Multiplicative.ofAdd κ) ?_
  intro R t
  let u := (t.app ⟨op (Spec R)⟩).toFunctor.obj ⟨⟨𝟙 (Spec R)⟩⟩
  exact ⟨_,_,hs₁ _ u,hs₂ _ u,one_mul _⟩
end HodgeAtoms.Stack

