module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_stable_map_square_obstruction_arrow
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.universal_square_precomp
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- The relative theories of two equivalent parameterizations of a stable map
are compatible under base change along the equivalence. -/
theorem stableMapRelativePOTData_precomp
    {B : Scheme.{0}} (Y : Over B) [Smooth Y.hom] (n : ℕ) (curveDim : ℤ)
    {X : StackOver (Spec (CommRingCat.of ℂ))} (hX : IsSeparatedDMFiniteType X)
    (bm : StackInGroupoids.Hom X.X (schemeStack B))
    (Φ₁ Φ₂ : X.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (p₀₁ p₀₂ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp₁ : liftStrongTrans.{1} p₀₁ ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism Y.hom n)
    (mp₂ : liftStrongTrans.{1} p₀₂ ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism Y.hom n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B))
    (τ : StackInGroupoids.Hom X.X X.X) (hτ : τ.IsFiberwiseEquiv) (eΦ : τ ≫ Φ₁ ≅ Φ₂) :

    let moduli : StackOver B := ⟨X.X, bm⟩
    let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
    let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
    let pp₁ : StackInGroupoids.Hom moduli.X BB.X :=
      Pseudofunctor.StrongTrans.vcomp Φ₁ (sliceExtensionMap p₀₁)
    let pp₂ : StackInGroupoids.Hom moduli.X BB.X :=
      Pseudofunctor.StrongTrans.vcomp Φ₂ (sliceExtensionMap p₀₂)
    let qq : StackInGroupoids.Hom CC.X BB.X :=
      sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
    ∀ (D₁ : StableMapRelativePOTData (U := twoFibreProductStack pp₁ qq) Y.hom curveDim
          moduli pp₁ qq (TauCeti.Stack.twoFiberProduct.fst pp₁ qq)
          (TauCeti.Stack.twoFiberProduct.snd pp₁ qq) (twoFibreProductComm pp₁ qq)
          (fun _ F => IsMixedStableMapTargetMap Y n Φ₁ p₀₁ mp₁ F))
       (D₂ : StableMapRelativePOTData (U := twoFibreProductStack pp₂ qq) Y.hom curveDim
          moduli pp₂ qq (TauCeti.Stack.twoFiberProduct.fst pp₂ qq)
          (TauCeti.Stack.twoFiberProduct.snd pp₂ qq) (twoFibreProductComm pp₂ qq)
          (fun _ F => IsMixedStableMapTargetMap Y n Φ₂ p₀₂ mp₂ F)),
      D₁.b = BB.toBase → D₂.b = BB.toBase →
      ∃ (i : StackInGroupoids.Hom BB.X BB.X)
        (_ : i.IsFiberwiseEquiv)
        (_ : (i ≫ BB.toBase : St BB.X ⟶ St (schemeStack B)) ≅ BB.toBase)
        (e : (τ ≫ pp₁ : St X.X ⟶ St BB.X) ≅ pp₂ ≫ i),
        D₁.pot.IsBaseChangeCompatible D₂.pot τ i e := by
  intro moduli BB CC pp₁ pp₂ qq D₁ D₂ hb₁ hb₂
  obtain ⟨θ, i, iC, sq, c, eC, eρ, hθ, hi, hiC, hpt, ⟨hw⟩, ⟨eF⟩⟩ :=
    exists_universalSquare_precomp Y n Φ₁ Φ₂ τ hτ eΦ hBG hBS hCG hCS D₁.valid.1 D₂.valid.1
  obtain ⟨hU, hd, hs, hf⟩ := twoFibreProductFst_nodal_inputs_of_slice Y n hX Φ₂ p₀₂
    mp₂ hBG hBS hCG hCS
  refine ⟨i, hi, hw, c, StableMapRelativePOTData.isBaseChangeCompatible_of_cartesian
    Y curveDim curveDim moduli moduli X.toBase pp₁ qq _ _ _ pp₂ qq _ _ _ D₁ D₂
    τ hτ θ hθ i hi iC hiC sq c eC eρ hpt ?_ eF hU (isSeparatedDMFiniteType_compactSpace hX)
    hd (isSeparatedDMFiniteType_hasQcqsDiagonal hX) hs hf⟩
  obtain ⟨w₁⟩ := D₁.valid.2.1
  obtain ⟨w₂⟩ := D₂.valid.2.1
  rw [hb₁] at w₁
  rw [hb₂] at w₂
  exact ⟨whiskerLeftIso (B := SchPseudofunctor.{0}) iC w₁.symm ≪≫
    (associator (B := SchPseudofunctor.{0}) iC qq BB.toBase).symm ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) eC BB.toBase ≪≫
    (associator (B := SchPseudofunctor.{0}) qq i BB.toBase) ≪≫ whiskerLeftIso (B := SchPseudofunctor.{0}) qq hw ≪≫ w₂⟩

end HodgeAtoms.Stack
