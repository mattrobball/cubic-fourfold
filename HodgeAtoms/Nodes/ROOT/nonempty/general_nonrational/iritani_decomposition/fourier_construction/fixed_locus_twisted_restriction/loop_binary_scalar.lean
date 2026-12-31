module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_component_scalar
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

theorem bigJFixed_loop_binary_scalar {D Q B₁ B₂ : StackInGroupoids.{0}}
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
    (χ : TauCeti.SplitTorus.characterGroup (Fin 1))
    (hs : ∀ (R : CommRingCat.{0}) (t : St[schemeStack (Spec R)] ⟶ St[Q]),
      let T := Spec R
      let z := ((t.vcomp f₀).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩
      let u := (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩
      ∃ r₁ r₂ : Γ(T, ⊤), BigJFixedLoopScalar x₁ η₁ b₁ L₀ T u r₁ ∧
        BigJFixedLoopScalar x₂ η₂ b₂ M₀ T u r₂ ∧
        r₁ * r₂ = (Scheme.Γ.map z.down.as.op) (splitTorusMonomial S₀ χ)) :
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
        r₁ * r₂ = (Scheme.Γ.map z.down.as.op) (splitTorusMonomial S₀ χ) := by
  intro R t
  obtain ⟨r₁,r₂,h₁,h₂,h⟩ := hs R t
  let u := (t.app ⟨op (Spec R)⟩).toFunctor.obj ⟨⟨𝟙 (Spec R)⟩⟩
  have h₁' := (BigJFixedLoopScalar_iff p η (a₁ ≫ b₁) L₀ (Spec R) u r₁).mp
    (bigJFixed_loop_component_scalar a₁ e₁ η η₁ he₁ b₁ L₀ (Spec R) u r₁ h₁)
  have h₂' := (BigJFixedLoopScalar_iff p η (a₂ ≫ b₂) M₀ (Spec R) u r₂).mp
    (bigJFixed_loop_component_scalar a₂ e₂ η η₂ he₂ b₂ M₀ (Spec R) u r₂ h₂)
  exact ⟨r₁,r₂,h₁',h₂',h⟩
end HodgeAtoms.Stack
