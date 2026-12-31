module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.coordinate
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.virtual_roof_families
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.quotient_cell

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] stableMapObjectProperty_isClosed smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GT(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- For a map of good pairs over a change of group with smooth map of quotients, the mixed stable
map spaces of the two pairs are related by a flat map over the change of group, and the virtual
class of the first is the flat pullback of the virtual class of the second. -/
theorem mixedVirtualClass_roof
    (X : SmoothProjectiveComplexVariety) (G H : Grp (Over S))
    [ModObj G.X X.over] [ModObj H.X X.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (hG : IsSplitTorusOver G) (hH : IsSplitTorusOver H)
    {m r : ℕ} (σ : GT(m) ⟶ G) (ρ : GT(r) ⟶ H) (hm : m = 1 ∨ m = 2) (hr : r = 1 ∨ r = 2)
    {v d v' d' : ℤ} (a : EdidinGrahamStablePair (K := ℂ) m v d)
    (b : EdidinGrahamStablePair (K := ℂ) r v' d')
    (Y : Over a.pair.quotient.left) (Z : Over b.pair.quotient.left)
    (c : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (c' : b.pair.torsorObject.E ⊗ X.over ⟶ (Over.map b.pair.quotient.hom).obj Z)
    {K : Over S} {actU : K ⊗ a.pair.torsorObject.E ⟶ a.pair.torsorObject.E}
    {actX : K ⊗ X.over ⟶ X.over}
    (hassoc : IsAlgebraicAssociatedBundle actU actX a.pair.torsorObject.π Y c)
    (hsqA : IsPullback c.left (fst a.pair.torsorObject.E X.over).left Y.hom a.pair.torsorObject.π.left)
    (hsq : IsPullback c'.left (fst b.pair.torsorObject.E X.over).left Z.hom b.pair.torsorObject.π.left)
    (φ : GT(m) ⟶ GT(r))
    (l : a.pair.torsorObject.E ⟶ b.pair.torsorObject.E) (u : Y.left ⟶ Z.left)
    (b₀ : a.pair.quotient.left ⟶ b.pair.quotient.left)
    (hb₀ : b₀ ≫ b.pair.quotient.hom = a.pair.quotient.hom)
    (hu : IsPullback u Y.hom Z.hom b₀)
    (hl : l.left ≫ b.pair.torsorObject.π.left = a.pair.torsorObject.π.left ≫ b₀)
    (hla : (φ.hom.hom ⊗ₘ (show ((torsorTotalSpace GT(m)).obj ⟨a.pair.quotient, a.pair.torsorObject⟩).X ⟶
        ((torsorTotalSpace GT(r)).obj ⟨b.pair.quotient, b.pair.torsorObject⟩).X from l)) ≫
          ((torsorTotalSpace GT(r)).obj ⟨b.pair.quotient, b.pair.torsorObject⟩).mod.smul =
      ((torsorTotalSpace GT(m)).obj ⟨a.pair.quotient, a.pair.torsorObject⟩).mod.smul ≫ l)
    (hc : c.left ≫ u = (l ▷ X.over).left ≫ c'.left)
    {s : ℕ} (hs : SmoothOfRelativeDimension s b₀) :
    let M := stableMapEquivariantChowStack X G hG n β σ
    let N := stableMapEquivariantChowStack X H hH n β ρ
    let p := stackActionQuotientForget GT(m) M.stack M.action
    let q := stackActionQuotientForget GT(r) N.stack N.action
    ∀ (hA : IsSeparatedDMFiniteType (a.mixed p)) (hB : IsSeparatedDMFiniteType (b.mixed q))
      (κ : N.action.action ⟶ (trivialCoherentAction (yonedaGrp.obj GT(r))
          (stackActionQuotientSliceStack GT(r) N.stack N.action).val).action)
      (_ : IsTorsorQuotientCoconeEvaluationId GT(r) N.stack
          (stackActionQuotientSliceStack GT(r) N.stack N.action) N.action κ (𝟙 _))
      (_ : M.action = N.action.restrictGroup (yonedaGrp.map φ))
      (δ : StackOver.Hom (stackActionQuotient GT(m) M.stack M.action)
          (stackActionQuotient GT(r) N.stack N.action))
      (_ : HEq δ (stackActionQuotientChangeGroupMap GT(r) φ N.stack N.action κ))
      {base base' : StackOver S} {e e' : ℤ} (smooth : SmoothAlgebraicStackOfDimension base e)
      (smooth' : SmoothAlgebraicStackOfDimension base' e')
      (_ : e = ((b.pair.dimension - r : ℕ) : ℤ)) (_ : e' = ((a.pair.dimension - m : ℕ) : ℤ))
      (degree : e + s = e')
      (f₁ : StackOver.Hom (b.mixed q) base) (f₂ : StackOver.Hom (a.mixed p) base')
      (E₁ : RelativePerfectObstructionTheory f₁.left hB.1 smooth.1)
      (E₂ : RelativePerfectObstructionTheory f₂.left hA.1 smooth'.1)
      {r₁ r₀ s₁ s₀ : ℕ} (H₁ : BehrendFantechiConeWitness hB smooth f₁ E₁ r₁ r₀)
      (H₂ : BehrendFantechiConeWitness hA smooth' f₂ E₂ s₁ s₀)
      (hd : (r₀ : ℤ) - r₁ = (s₀ : ℤ) - s₁),
      IsMixedStableMapObstructionArrow X H hH ρ n β b Z c' hB base smooth f₁ E₁ →
      IsMixedStableMapObstructionArrow X G hG σ n β a Y c hA base' smooth' f₂ E₂ →
      ∃ (τ : StackOver.Hom (a.mixed p) (b.mixed q)) (flat : IsFlatMorphismDMStacks τ.left)
        (pure : IsPureRelativeDimensionDMStacks τ.left s),
        Nonempty ((τ.left ≫ (b.toQuotient q).left :
            (a.mixed p).X.toSchPseudofunctor ⟶
              (stackActionQuotient GT(r) N.stack N.action).X.toSchPseudofunctor) ≅
          (a.toQuotient p).left ≫ δ.left) ∧
        rationalChowReindex (X := (a.mixed p).X)
          (show e + (r₀ : ℤ) - r₁ + s = e' + s₀ - s₁ by omega)
          (rationalChowFlatPullback hA hB τ flat s pure _
            (behrendFantechiVirtualClass hB smooth f₁ E₁ H₁)) =
          behrendFantechiVirtualClass hA smooth' f₂ E₂ H₂ := by
  intro M N p q hA hB κ hκ hact δ hδ base base' e e' smooth smooth' he he' degree f₁ f₂ E₁ E₂
    r₁ r₀ s₁ s₀ H₁ H₂ hd h₁ h₂
  obtain ⟨Φ, Ψ, hΦb, hΨb, hΦ, hΨ, α, ⟨R, hR, k, hkn, hk⟩, τ, flat, pure, t, -, i, hv⟩ :=
    mixedVirtualClass_roof_families X G H n β hG hH σ ρ hm hr a b Y Z c c' hassoc hsqA hsq l u b₀
      hb₀ hu hl hc hs hA hB smooth smooth' he he' degree f₁ f₂ E₁ E₂ H₁ H₂ hd h₁ h₂
  have hbase := sliceToBase_of_totalComparison b₀ (stableMapSlicePseudofunctor Y.hom n)
    (stableMapSlicePseudofunctor Z.hom n) α R hR
  exact ⟨τ, flat, pure, naturalMixedStableMap_quotientCell X G H n β hG hH σ ρ hr a b Y Z c c' hsq
    φ l u b₀ hb₀ hl hla hc hB Φ Ψ hΦb hΨb hΦ hΨ α (eqToIso hbase) R hR k hkn hk κ hκ hact δ hδ
    τ.left i ⟨t⟩, hv⟩

end HodgeAtoms
