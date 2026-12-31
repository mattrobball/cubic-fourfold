module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.raised_along

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.descent_raised
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "Mod[" X "]" => DifferentialStackModules X
local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "deg(" X "," n ")" => singleFunctor (DifferentialStackModules X) n
local notation "single(" g "," hX "," hY "," n "," M ")" =>
  ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism g hX hY) n M

/-- **Raising a theory along two maps to a smooth scheme.** Let `B₁ = D × Y` and `B₂ = B₁ × Y`, and let `X`
have a theory `E` over `D` and maps `t₁, t₂` to `Y` whose differentials lift to maps `σ₁, σ₂` into `E`. Then the
cone of `σ₂` followed by the map from `E` to the cone of `σ₁` is the complex of a theory over `B₂` with the
same virtual class. -/
theorem exists_raisedTwice {K : Type} [Field K]
    {X D B₁ B₂ : StackOver (Spec (CommRingCat.of K))} {Y : Over (Spec (CommRingCat.of K))} [Smooth Y.hom]
    {b : ℤ} {r₁ r₀ c : ℕ} (hX : IsSeparatedDMFiniteType X)
    (hD : SmoothAlgebraicStackOfDimension D b) (hB₁ : SmoothAlgebraicStackOfDimension B₁ (b + c))
    (hB₂ : SmoothAlgebraicStackOfDimension B₂ (b + c + c))
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K))))
    (π₁ : StackOver.Hom B₁ D) (v₁ : StackOver.Hom B₁ (schemeOverStack Y))
    (hπ₁ : IsRepresentableWith (HoldsViaSome @Smooth) π₁.left)
    (sq₁ : IsTwoCartesian v₁.left π₁.left (schemeStackMap Y.hom) D.toBase)
    (π₂ : StackOver.Hom B₂ B₁) (v₂ : StackOver.Hom B₂ (schemeOverStack Y))
    (hπ₂ : IsRepresentableWith (HoldsViaSome @Smooth) π₂.left)
    (sq₂ : IsTwoCartesian v₂.left π₂.left (schemeStackMap Y.hom) B₁.toBase)
    (p : StackOver.Hom X D) (p₁ : StackOver.Hom X B₁) (p₂ : StackOver.Hom X B₂)
    (e₁ : ((𝟙 X.X.toSchPseudofunctor : X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≫ p.left :
      X.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor) ≅ p₁.left ≫ π₁.left)
    (e₂ : ((𝟙 X.X.toSchPseudofunctor : X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≫ p₁.left :
      X.X.toSchPseudofunctor ⟶ B₁.X.toSchPseudofunctor) ≅ p₂.left ≫ π₂.left)
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := D.X) p.left hX.1 hD.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hD p r₁ r₀)
    (t₁ t₂ : StackInGroupoids.Hom X.X (schemeStack Y.left))
    (et₁ : Cell(X.X, schemeStack Y.left; p₁.left.vcomp v₁.left, t₁))
    (et₂ : Cell(X.X, schemeStack Y.left; p₂.left.vcomp v₂.left, t₂))
    (d₁ : Cell(X.X, schemeStack (Spec (CommRingCat.of K)); t₁.vcomp (schemeStackMap Y.hom),
      p.left.vcomp D.toBase))
    (d₂ : Cell(X.X, schemeStack (Spec (CommRingCat.of K)); t₂.vcomp (schemeStackMap Y.hom),
      p.left.vcomp D.toBase))
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.hom)) (Ω : Mod[schemeStack Y.left])
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack Y.left).toSchPseudofunctor)) Ω)
    (φ : (deg(schemeStack Y.left,0)).obj Ω ≅ A.cotangentObject (SDM Y.left) hS)
    (hr₁ : EtaleModuleHasRank ((SheafOfModules.restrictScalars (structureSheafComparison X.X).inv).obj
      (dmModulePullbackObj (SDM Y.left) hX.1 t₁ Ω)) c)
    (hr₂ : EtaleModuleHasRank ((SheafOfModules.restrictScalars (structureSheafComparison X.X).inv).obj
      (dmModulePullbackObj (SDM Y.left) hX.1 t₂ Ω)) c)
    (σ₁ : (deg(X.X,0)).obj (dmModulePullbackObj (SDM Y.left) hX.1 t₁ Ω) ⟶ Q.obj E.resolution)
    (σ₂ : (deg(X.X,0)).obj (dmModulePullbackObj (SDM Y.left) hX.1 t₂ Ω) ⟶ Q.obj E.resolution)
    (lift₁ : single(t₁,(SDM Y.left),hX.1,0,Ω) ≫ σ₁ ≫ E.morphism =
      (dmStackDerivedPullback t₁ (SDM Y.left) hX.1).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Y.left) hX.1 hS hD.1 (schemeStackMap Y.hom) p.left t₁ D.toBase
          d₁ A E.presentation).val)
    (lift₂ : single(t₂,(SDM Y.left),hX.1,0,Ω) ≫ σ₂ ≫ E.morphism =
      (dmStackDerivedPullback t₂ (SDM Y.left) hX.1).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Y.left) hX.1 hS hD.1 (schemeStackMap Y.hom) p.left t₂ D.toBase
          d₂ A E.presentation).val) :
    ∃ (C : RelativePerfectObstructionTheory (X := X.X) (Y := B₂.X) p₂.left hX.1 hB₂.1)
      (hC : BehrendFantechiConeWitness (E := C) hX hB₂ p₂ (r₁ + c + c) r₀)
      (E₁ : DerivedCategory Mod[X.X]) (x₁ : Q.obj E.resolution ⟶ E₁)
      (w₁ : E₁ ⟶ ((deg(X.X,0)).obj (dmModulePullbackObj (SDM Y.left) hX.1 t₁ Ω))⟦(1 : ℤ)⟧)
      (x₂ : E₁ ⟶ Q.obj C.resolution)
      (w₂ : Q.obj C.resolution ⟶
        ((deg(X.X,0)).obj (dmModulePullbackObj (SDM Y.left) hX.1 t₂ Ω))⟦(1 : ℤ)⟧),
      Triangle.mk σ₁ x₁ w₁ ∈ distTriang _ ∧ Triangle.mk (σ₂ ≫ x₁) x₂ w₂ ∈ distTriang _ ∧
      rationalChowReindex (X := X.X)
        (show b + (c : ℤ) + c + (r₀ : ℤ) - ((r₁ + c + c : ℕ) : ℤ) = b + (r₀ : ℤ) - r₁ by push_cast; omega)
        (behrendFantechiVirtualClass hX hB₂ p₂ C hC) = behrendFantechiVirtualClass hX hD p E hE := by
  have hc₁ : π₁.left ≫ D.toBase = B₁.toBase := Over.w π₁
  have hd' : p.left ≫ D.toBase = p₁.left ≫ B₁.toBase := (Over.w p).trans (Over.w p₁).symm
  let d₂' : Cell(X.X, schemeStack (Spec (CommRingCat.of K)); t₂.vcomp (schemeStackMap Y.hom),
      p₁.left.vcomp B₁.toBase) := d₂ ≪≫ eqToIso hd'
  obtain ⟨C₁, hC₁, x₁, w₁, T₁, c₁, cl₁⟩ := exists_raisedAlong hX hB₁ hD hS π₁ v₁ hπ₁ sq₁ p p₁ e₁ E hE
    t₁ et₁ d₁ A Ω hΩ φ hr₁ σ₁ lift₁ rfl
  have lift : single(t₂,(SDM Y.left),hX.1,0,Ω) ≫ (σ₂ ≫ x₁) ≫ C₁.morphism =
      (dmStackDerivedPullback t₂ (SDM Y.left) hX.1).map φ.hom ≫
        (RelativeDmCotangentDescent (SDM Y.left) hX.1 hS hB₁.1 (schemeStackMap Y.hom) p₁.left t₂ B₁.toBase
          d₂' A C₁.presentation).val := by
    rw [Category.assoc, c₁]
    have h := congrArg (· ≫ (dmDerivedPullbackIdentityIso X.X hX.1).inv.app _ ≫
      (RelativeDmCotangentDescent hX.1 hX.1 hD.1 hB₁.1 p.left p₁.left (𝟙 _) π₁.left e₁
        E.presentation C₁.presentation).val) lift₂
    simp only [Category.assoc] at h
    refine h.trans (congrArg (_ ≫ ·) ?_)
    exact descent_raised hX.1 hB₁.1 hD.1 hS e₁ (eqToIso hc₁) d₂ d₂' A E.presentation C₁.presentation
  obtain ⟨C₂, hC₂, x₂, w₂, T₂, -, cl₂⟩ := exists_raisedAlong hX hB₂ hB₁ hS π₂ v₂ hπ₂ sq₂ p₁ p₂ e₂ C₁
    hC₁ t₂ et₂ d₂' A Ω hΩ φ hr₂ (σ₂ ≫ x₁) lift rfl
  refine ⟨C₂, hC₂, _, x₁, w₁, x₂, w₂, T₁, T₂, ?_⟩
  rw [← cl₁, ← cl₂, rationalChowReindex_trans_apply]

end HodgeAtoms.Stack
