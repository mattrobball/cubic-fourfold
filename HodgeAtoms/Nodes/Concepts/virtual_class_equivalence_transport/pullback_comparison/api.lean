module

public import HodgeAtoms.Nodes.Concepts.is_stable_map_square_obstruction_arrow
import all HodgeAtoms.Nodes.Concepts.is_stable_map_square_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_flat_pullback
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_precomp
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

/-- A flat reparameterization of the same stable-map family pulls back
the virtual class of one square to the virtual class of the other. -/
theorem IsStableMapSquareObstructionArrow.virtualClass_eq_of_pullback_comparison
    {B : Scheme.{0}} (Y : Over B) [Smooth Y.hom] (n : ℕ) (curveDim : ℤ)
    (u : StackInGroupoids.Hom (schemeStack B) (schemeStack SpecC))
    {X base : StackOver SpecC} {b : ℤ} {r₁ r₀ s₁ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension ⟨schemeStack B, u⟩ b)
    (smooth : SmoothAlgebraicStackOfDimension base b)
    (p : StackOver.Hom X ⟨schemeStack B, u⟩) (p₁ p₂ : StackOver.Hom X base)
    (E₁ : RelativePerfectObstructionTheory (X := X.X) (Y := base.X) p₁.left hX.1 smooth.1)
    (E₂ : RelativePerfectObstructionTheory (X := X.X) (Y := base.X) p₂.left hX.1 smooth.1)
    (H₁ : BehrendFantechiConeWitness hX smooth p₁ E₁ r₁ r₀)
    (H₂ : BehrendFantechiConeWitness hX smooth p₂ E₂ s₁ s₀)
    (Φ₁ Φ₂ : X.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (p₀₁ p₀₂ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp₁ : liftStrongTrans.{1} p₀₁ ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism Y.hom n)
    (mp₂ : liftStrongTrans.{1} p₀₂ ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism Y.hom n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B))
    (τ : StackOver.Hom X X) (hτ : τ.left.IsFiberwiseEquiv)
    (flat : IsFlatMorphismDMStacks τ.left) (pure : IsPureRelativeDimensionDMStacks τ.left 0)
    (hp : τ.left.vcomp p.left = p.left)
    (eΦ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.X.toSchPseudofunctor) (G := sliceExtension (stableMapSlicePseudofunctor Y.hom n)))
      (Pseudofunctor.StrongTrans.vcomp τ.left Φ₁) Φ₂)
    (hd : b + (r₀ : ℤ) - r₁ = b + (s₀ : ℤ) - s₁) :
  let moduli : StackOver B := ⟨X.X, p.left⟩
  IsStableMapSquareObstructionArrow Y n curveDim moduli Φ₁ p₀₁ mp₁ hBG hBS hCG hCS
    (base := base) hX.1 smooth.1 p₁.left E₁ →
  IsStableMapSquareObstructionArrow Y n curveDim moduli Φ₂ p₀₂ mp₂ hBG hBS hCG hCS
    (base := base) hX.1 smooth.1 p₂.left E₂ →
  behrendFantechiVirtualClass hX smooth p₂ E₂ H₂ =
    rationalChowReindex (X := X.X) hd (rationalChowReindex (X := X.X) (Int.add_zero _)
      (rationalChowFlatPullback hX hX τ flat 0 pure _
        (behrendFantechiVirtualClass hX smooth p₁ E₁ H₁))) := by
  intro moduli ha₁ ha₂
  let hB₀ := (schemeStack_isDeligneMumford B).isAlgebraicStack
  let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
  let pp₁ : StackInGroupoids.Hom moduli.X BB.X :=
    Pseudofunctor.StrongTrans.vcomp Φ₁ (sliceExtensionMap p₀₁)
  let pp₂ : StackInGroupoids.Hom moduli.X BB.X :=
    Pseudofunctor.StrongTrans.vcomp Φ₂ (sliceExtensionMap p₀₂)
  refine Exists.elim ha₁ fun D₁ ⟨hb₁, h₁⟩ => ?_
  refine Exists.elim ha₂ fun D₂ ⟨hb₂, h₂⟩ => ?_
  obtain ⟨i, hi, hw, e, compat⟩ := stableMapRelativePOTData_precomp Y n curveDim hX p.left
    Φ₁ Φ₂ p₀₁ p₀₂ mp₁ mp₂ hBG hBS hCG hCS τ.left hτ eΦ D₁ D₂ hb₁ hb₂
  -- Transport the whole factorization, including the dependent transitivity
  -- witnesses, before unpacking the absolute obstruction theories.
  let data (pp : StackInGroupoids.Hom X.X BB.X) (hC : IsAlgebraicStack BB.X)
      (R : RelativePerfectObstructionTheory pp hX.1 hC) (f : StackOver.Hom X base)
      (E : RelativePerfectObstructionTheory (X := X.X) (Y := base.X) f.left hX.1 smooth.1)
      (b₀ : StackInGroupoids.Hom BB.X (schemeStack B)) : Prop :=
    ∃ (hf : moduli.toBase = pp.vcomp b₀)
      (P : RelativeDmCotangentPresentation moduli.toBase)
      (T : StackCotangentTransitivityForComposite pp b₀ hX.1 hC hB₀ R.presentation (hf ▸ P))
      (A : StableMapAbsoluteObstructionTheory pp b₀ moduli.toBase hf hX.1 hC hB₀ R P T)
      (j : DerivedCategory.Q.obj E.resolution ≅ A.homotopyFiber.fiber)
      (e : StackInGroupoids.Hom base.X (schemeStack B))
      (_ : ∀ V, (e.app V).toFunctor.IsEquivalence)
      (he : moduli.toBase = f.left.vcomp e)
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
  have sm : IsSmoothOver BB := Eq.mp
    (congrArg (fun b₀ => IsSmoothOver (StackOver.mk BB.X b₀ : StackOver B)) hb₁) D₁.hB_dim.2.1
  have ha := Eq.mp (congrArg (data pp₁ D₁.hB D₁.pot p₁ E₁) hb₁) h₁
  have hb := Eq.mp (congrArg (data pp₂ D₂.hB D₂.pot p₂ E₂) hb₂) h₂
  refine Exists.elim ha fun hf₁ hs => hs.elim fun P₁ hs => hs.elim fun T₁ hs =>
    hs.elim fun A₁ hs => hs.elim fun j₁ hs => hs.elim fun i₁ hs =>
    hs.elim fun hi₁ hs => hs.elim fun e₁ hs => hs.elim fun t₁ he₁ => ?_
  refine Exists.elim hb fun hf₂ hs => hs.elim fun P₂ hs => hs.elim fun T₂ hs =>
    hs.elim fun A₂ hs => hs.elim fun j₂ hs => hs.elim fun i₂ hs =>
    hs.elim fun hi₂ hs => hs.elim fun e₂ hs => hs.elim fun t₂ he₂ => ?_
  refine behrendFantechiVirtualClass_eq_flatPullback_of_relative (C := BB.X) u hX hB smooth smooth p p₁ p₂
    i₁ i₂ hi₁ hi₂ e₁ e₂ E₁ E₂ H₁ H₂ P₁ P₂ t₁ t₂ D₁.hB BB.toBase sm pp₁ pp₂ hf₁ hf₂
    D₁.pot D₂.pot T₁ T₂ A₁ A₂ j₁ j₂ τ hτ flat pure hp i hi hw e compat ?_ ?_ hd
  · exact he₁
  · exact he₂

end HodgeAtoms
