module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.stage_marking_swap.cube
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change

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

attribute [local instance] stableMapObjectProperty_isClosed
open Bicategory

/-- A self-equivalence over the base relabelling the family preserves the virtual cycle. -/
theorem IsStableMapSquareObstructionArrow.virtualClass_eq_of_relabel
    {B : Scheme.{0}} (Y : Over B) [Smooth Y.hom] (n : ℕ) (curveDim : ℤ)
    (u : StackInGroupoids.Hom (schemeStack B) (schemeStack SpecC))
    {X base : StackOver SpecC} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension ⟨schemeStack B, u⟩ b)
    (smooth : SmoothAlgebraicStackOfDimension base b)
    (p : StackOver.Hom X ⟨schemeStack B, u⟩) (p₁ : StackOver.Hom X base)
    (E₁ : RelativePerfectObstructionTheory (X := X.X) (Y := base.X) p₁.left hX.1 smooth.1)
    (H₁ : BehrendFantechiConeWitness hX smooth p₁ E₁ r₁ r₀)
    (Φ₁ : X.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (p₀₁ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp₁ : liftStrongTrans.{1} p₀₁ ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism Y.hom n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B))
    (τ : StackOver.Hom X X) (hτ : τ.left.IsFiberwiseEquiv)
    (flat : IsFlatMorphismDMStacks τ.left) (pure : IsPureRelativeDimensionDMStacks τ.left 0)
    (hp : τ.left.vcomp p.left = p.left)
    (σ : Equiv.Perm (Fin n))
    (hP : ∀ (U : LocallyDiscrete (Over B)ᵒᵖ) (η : (markedMapSlicePseudofunctor Y.hom n).obj U),
      (stableMapObjectProperty Y.hom n).prop U η →
        (stableMapObjectProperty Y.hom n).prop U
          ⟨⟨η.of.obj.reindex σ.toEmbedding, η.of.property⟩⟩)
    (eΦ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.X.toSchPseudofunctor) (G := sliceExtension (stableMapSlicePseudofunctor Y.hom n)))
      (τ.left.vcomp Φ₁) (Φ₁.vcomp (sliceExtensionMap
      (markedMapReindexSlice Y.hom n (stableMapObjectProperty Y.hom n) σ hP)))) :
  let moduli : StackOver B := ⟨X.X, p.left⟩
  IsStableMapSquareObstructionArrow Y n curveDim moduli Φ₁ p₀₁ mp₁ hBG hBS hCG hCS
    (base := base) hX.1 smooth.1 p₁.left E₁ →
  behrendFantechiVirtualClass hX smooth p₁ E₁ H₁ =
    (rationalChowReindex (X := X.X) (Int.add_zero _)
      (rationalChowFlatPullback hX hX τ flat 0 pure _
        (behrendFantechiVirtualClass hX smooth p₁ E₁ H₁))) := by
  intro moduli ha₁
  let hB₀ := (schemeStack_isDeligneMumford B).isAlgebraicStack
  let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
  let pp₁ : StackInGroupoids.Hom moduli.X BB.X :=
    Pseudofunctor.StrongTrans.vcomp Φ₁ (sliceExtensionMap p₀₁)
  refine Exists.elim ha₁ fun D₁ ⟨hb₁, h₁⟩ => ?_
  let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
  let qq : StackInGroupoids.Hom CC.X BB.X :=
    sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
  obtain ⟨θ, i, iC, sq, c, eC, eρ, hθ, hi, hiC, hpt, ⟨hw⟩, ⟨eF⟩⟩ :=
    mixedSwap_cube Y n Φ₁ τ.left hτ σ hP eΦ hBG hBS hCG hCS D₁.valid.1
  obtain ⟨hU, hd, hs, hf⟩ := twoFibreProductFst_nodal_inputs_of_slice Y n hX Φ₁ p₀₁
    mp₁ hBG hBS hCG hCS
  have compat := StableMapRelativePOTData.isBaseChangeCompatible_of_cartesian
    Y curveDim curveDim moduli moduli X.toBase pp₁ qq _ _ _ pp₁ qq _ _ _ D₁ D₁
    τ.left hτ θ hθ i hi iC hiC sq c eC eρ hpt (by
      obtain ⟨w₁⟩ := D₁.valid.2.1
      obtain ⟨w₂⟩ := D₁.valid.2.1
      rw [hb₁] at w₁
      rw [hb₁] at w₂
      exact ⟨whiskerLeftIso (B := SchPseudofunctor.{0}) iC w₁.symm ≪≫
        (associator (B := SchPseudofunctor.{0}) iC qq BB.toBase).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) eC BB.toBase ≪≫
        (associator (B := SchPseudofunctor.{0}) qq i BB.toBase) ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) qq hw ≪≫ w₂⟩) eF hU (isSeparatedDMFiniteType_compactSpace hX)
    hd (isSeparatedDMFiniteType_hasQcqsDiagonal hX) hs hf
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
  refine Exists.elim ha fun hf₁ hs => hs.elim fun P₁ hs => hs.elim fun T₁ hs =>
    hs.elim fun A₁ hs => hs.elim fun j₁ hs => hs.elim fun i₁ hs =>
    hs.elim fun hi₁ hs => hs.elim fun e₁ hs => hs.elim fun t₁ he₁ => ?_
  refine behrendFantechiVirtualClass_eq_flatPullback_of_relative (C := BB.X) u hX hB smooth smooth p p₁ p₁
    i₁ i₁ hi₁ hi₁ e₁ e₁ E₁ E₁ H₁ H₁ P₁ P₁ t₁ t₁ D₁.hB BB.toBase sm pp₁ pp₁ hf₁ hf₁
    D₁.pot D₁.pot T₁ T₁ A₁ A₁ j₁ j₁ τ hτ flat pure hp i hi hw c compat ?_ ?_ rfl
  · exact he₁
  · exact he₁

end HodgeAtoms
