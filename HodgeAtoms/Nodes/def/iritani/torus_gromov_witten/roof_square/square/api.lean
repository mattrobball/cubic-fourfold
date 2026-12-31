module

public import HodgeAtoms.Nodes.Concepts.is_stable_map_square_obstruction_arrow
import all HodgeAtoms.Nodes.Concepts.is_stable_map_square_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.relative
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "SpecC" => Spec (CommRingCat.of ℂ)

/-- To compare square obstruction arrows after flat base change it suffices
to compare the relative obstruction data over the two curve stacks. -/
theorem IsStableMapSquareObstructionArrow.virtualClass_eq_of_relative_square
    {B : Scheme.{0}} (Y : Over B) [Smooth Y.hom] (n : ℕ) (curveDim : ℤ)
    (u : StackInGroupoids.Hom (schemeStack B) (schemeStack SpecC))
    {B' : Scheme.{0}} (Y' : Over B') [Smooth Y'.hom] (curveDim' : ℤ)
    (u' : StackInGroupoids.Hom (schemeStack B') (schemeStack SpecC))
    {X X' base base' : StackOver SpecC} {b b' : ℤ} {r₁ r₀ s₁ s₀ s : ℕ}
    (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension ⟨schemeStack B, u⟩ b)
    (smooth : SmoothAlgebraicStackOfDimension base b)
    (hX' : IsSeparatedDMFiniteType X')
    (hB' : SmoothAlgebraicStackOfDimension ⟨schemeStack B', u'⟩ b')
    (smooth' : SmoothAlgebraicStackOfDimension base' b')
    (p : StackOver.Hom X ⟨schemeStack B, u⟩) (p₁ : StackOver.Hom X base)
    (E₁ : RelativePerfectObstructionTheory (X := X.X) (Y := base.X) p₁.left hX.1 smooth.1)
    (p' : StackOver.Hom X' ⟨schemeStack B', u'⟩) (p₂ : StackOver.Hom X' base')
    (E₂ : RelativePerfectObstructionTheory (X := X'.X) (Y := base'.X) p₂.left hX'.1 smooth'.1)
    (H₁ : BehrendFantechiConeWitness hX smooth p₁ E₁ r₁ r₀)
    (H₂ : BehrendFantechiConeWitness hX' smooth' p₂ E₂ s₁ s₀)
    (Φ₁ : X.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (p₀₁ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp₁ : liftStrongTrans.{1} p₀₁ ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism Y.hom n)
    (Φ₂ : X'.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y'.hom n))
    (p₀₂ : stableMapSlicePseudofunctor Y'.hom n ⟶ prestableCurveStack n B')
    (mp₂ : liftStrongTrans.{1} p₀₂ ≫ markedCurveStackLiftToFamilies n B' ≅ forgetfulMorphism Y'.hom n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B))
    (hBG' : ∀ V : (Over B')ᵒᵖ, IsGroupoid ((prestableCurveStack n B').obj ⟨V⟩))
    (hBS' : (prestableCurveStack n B').IsStack (Scheme.fppfTopology.over B'))
    (hCG' : ∀ V : (Over B')ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B').obj ⟨V⟩))
    (hCS' : ((universalPrestableCurve.{0} n).over B').IsStack (Scheme.fppfTopology.over B'))
    (τ : StackOver.Hom X' X)
    (flat : IsFlatMorphismDMStacks τ.left) (pure : IsPureRelativeDimensionDMStacks τ.left s)
    (j : StackOver.Hom ⟨schemeStack B', u'⟩ ⟨schemeStack B, u⟩)
    (t : (τ.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅
      p'.left ≫ j.left)
    (hjFlat : IsRepresentableWith (HoldsViaSome @Flat) j.left)
    (sqT : IsTwoCartesianWithCell p.left j.left τ.left p'.left t)
    (degree : b + s = b') (hd : (r₀ : ℤ) - r₁ = (s₀ : ℤ) - s₁) :
  let moduli : StackOver B := ⟨X.X, p.left⟩
  let moduli' : StackOver B' := ⟨X'.X, p'.left⟩
  let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
  let pp₁ : StackInGroupoids.Hom moduli.X BB.X :=
    Pseudofunctor.StrongTrans.vcomp Φ₁ (sliceExtensionMap p₀₁)
  let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
  let qq : StackInGroupoids.Hom CC.X BB.X :=
    sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
  let BB' := StackOver.ofSlice (prestableCurveStack n B') hBG' hBS'
  let pp₂ : StackInGroupoids.Hom moduli'.X BB'.X :=
    Pseudofunctor.StrongTrans.vcomp Φ₂ (sliceExtensionMap p₀₂)
  let CC' := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B') hCG' hCS'
  let qq' : StackInGroupoids.Hom CC'.X BB'.X :=
    sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B')
  IsStableMapSquareObstructionArrow Y n curveDim moduli Φ₁ p₀₁ mp₁ hBG hBS hCG hCS
    (base := base) hX.1 smooth.1 p₁.left E₁ →
  IsStableMapSquareObstructionArrow Y' n curveDim' moduli' Φ₂ p₀₂ mp₂ hBG' hBS' hCG' hCS'
    (base := base') hX'.1 smooth'.1 p₂.left E₂ →
  (∀ (D₁ : StableMapRelativePOTData (U := twoFibreProductStack pp₁ qq) Y.hom curveDim
        moduli pp₁ qq (TauCeti.Stack.twoFiberProduct.fst pp₁ qq)
        (TauCeti.Stack.twoFiberProduct.snd pp₁ qq) (twoFibreProductComm pp₁ qq)
        (fun _ F => IsMixedStableMapTargetMap Y n Φ₁ p₀₁ mp₁ F))
     (D₂ : StableMapRelativePOTData (U := twoFibreProductStack pp₂ qq') Y'.hom curveDim'
        moduli' pp₂ qq' (TauCeti.Stack.twoFiberProduct.fst pp₂ qq')
        (TauCeti.Stack.twoFiberProduct.snd pp₂ qq') (twoFibreProductComm pp₂ qq')
        (fun _ F => IsMixedStableMapTargetMap Y' n Φ₂ p₀₂ mp₂ F)),
    D₁.b = BB.toBase → D₂.b = BB'.toBase →
    ∃ (i : StackInGroupoids.Hom BB'.X BB.X)
      (_ : IsRepresentableWith (HoldsViaSome @Flat) i)
      (_ : (i ≫ BB.toBase : BB'.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅
        BB'.toBase ≫ j.left)
      (e : (τ.left ≫ pp₁ : X'.X.toSchPseudofunctor ⟶ BB.X.toSchPseudofunctor) ≅ pp₂ ≫ i),
      IsTwoCartesianWithCell pp₁ i τ.left pp₂ e ∧
      D₁.pot.IsBaseChangeCompatible D₂.pot τ.left i e) →
  rationalChowReindex (X := X'.X) (show b + (r₀ : ℤ) - r₁ + s = b' + s₀ - s₁ by omega)
    (rationalChowFlatPullback hX' hX τ flat s pure _ (behrendFantechiVirtualClass hX smooth p₁ E₁ H₁)) =
    behrendFantechiVirtualClass hX' smooth' p₂ E₂ H₂ := by
  intro moduli moduli' BB pp₁ CC qq BB' pp₂ CC' qq' ha₁ ha₂ hc
  let hB₀ := (schemeStack_isDeligneMumford B).isAlgebraicStack
  let hB₀' := (schemeStack_isDeligneMumford B').isAlgebraicStack
  refine Exists.elim ha₁ fun D₁ ⟨hb₁, h₁⟩ => ?_
  refine Exists.elim ha₂ fun D₂ ⟨hb₂, h₂⟩ => ?_
  obtain ⟨i, hi, hw, e, sqE, compat⟩ := hc D₁ D₂ hb₁ hb₂
  -- Transport the whole factorization, including the dependent transitivity
  -- witnesses, before unpacking the absolute obstruction theories.
  let data {B : Scheme.{0}} {X base : StackOver SpecC} {b : ℤ}
      (moduliBase : StackInGroupoids.Hom X.X (schemeStack B))
      (BB : StackOver B) (hX : IsSeparatedDMFiniteType X)
      (smooth : SmoothAlgebraicStackOfDimension base b)
      (hB₀ : IsAlgebraicStack (schemeStack B))
      (pp : StackInGroupoids.Hom X.X BB.X) (hC : IsAlgebraicStack BB.X)
      (R : RelativePerfectObstructionTheory pp hX.1 hC) (f : StackOver.Hom X base)
      (E : RelativePerfectObstructionTheory (X := X.X) (Y := base.X) f.left hX.1 smooth.1)
      (b₀ : StackInGroupoids.Hom BB.X (schemeStack B)) : Prop :=
    ∃ (hf : moduliBase = pp.vcomp b₀)
      (P : RelativeDmCotangentPresentation moduliBase)
      (T : StackCotangentTransitivityForComposite pp b₀ hX.1 hC hB₀ R.presentation (hf ▸ P))
      (A : StableMapAbsoluteObstructionTheory pp b₀ moduliBase hf hX.1 hC hB₀ R P T)
      (j : DerivedCategory.Q.obj E.resolution ≅ A.homotopyFiber.fiber)
      (e : StackInGroupoids.Hom base.X (schemeStack B))
      (_ : ∀ V, (e.app V).toFunctor.IsEquivalence)
      (he : moduliBase = f.left.vcomp e)
      (t : StackCotangentTransitivityForComposite (X := X.X) (B := base.X) (S := schemeStack B)
        f.left e hX.1 smooth.1 hB₀ E.presentation (he ▸ P)),
      let transport : ∀ {g g' : StackInGroupoids.Hom X.X (schemeStack B)}
          (eqn : g = g') (Q : RelativeDmCotangentPresentation g),
          (eqn ▸ Q : RelativeDmCotangentPresentation g').cotangentObject hX.1 hB₀ =
            Q.cotangentObject hX.1 hB₀ := by
        intro g g' eqn Q
        cases eqn
        rfl
      E.morphism = j.hom ≫ A.morphism ≫ eqToHom (transport hf P) ≫
        eqToHom (transport he P).symm ≫
        relativeDmCotangentChangeBaseMap e _ t.chartComparison hX.1 smooth.1 hB₀
  have sm : IsSmoothOver BB' := Eq.mp
    (congrArg (fun b₀ => IsSmoothOver (StackOver.mk BB'.X b₀ : StackOver B')) hb₂) D₂.hB_dim.2.1
  have ha := Eq.mp (congrArg (data p.left BB hX smooth hB₀ pp₁ D₁.hB D₁.pot p₁ E₁) hb₁) h₁
  have hb := Eq.mp (congrArg (data p'.left BB' hX' smooth' hB₀' pp₂ D₂.hB D₂.pot p₂ E₂) hb₂) h₂
  refine Exists.elim ha fun hf₁ hs => hs.elim fun P₁ hs => hs.elim fun T₁ hs =>
    hs.elim fun A₁ hs => hs.elim fun j₁ hs => hs.elim fun i₁ hs =>
    hs.elim fun hi₁ hs => hs.elim fun e₁ hs => hs.elim fun t₁ he₁ => ?_
  refine Exists.elim hb fun hf₂ hs => hs.elim fun P₂ hs => hs.elim fun T₂ hs =>
    hs.elim fun A₂ hs => hs.elim fun j₂ hs => hs.elim fun i₂ hs =>
    hs.elim fun hi₂ hs => hs.elim fun e₂ hs => hs.elim fun t₂ he₂ => ?_
  refine behrendFantechiVirtualClass_eq_flatPullback_of_relative_square (C := BB.X) (C' := BB'.X)
    u u' hX hB hX' hB' smooth smooth' p p' p₁ p₂ i₁ i₂ hi₁ hi₂ e₁ e₂ E₁ E₂ H₁ H₂ P₁ P₂
    t₁ t₂ D₁.hB D₂.hB BB.toBase BB'.toBase sm pp₁ pp₂ hf₁ hf₂ D₁.pot D₂.pot T₁ T₂ A₁ A₂
    j₁ j₂ τ flat pure j i hw e t hi hjFlat sqE sqT degree compat ?_ ?_ hd
  · exact he₁
  · exact he₂

end HodgeAtoms
