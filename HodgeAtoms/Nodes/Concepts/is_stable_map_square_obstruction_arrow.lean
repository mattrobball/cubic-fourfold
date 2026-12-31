module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The theory `E` on `fl : M → base` is obtained from the stable-map square of the family
classified by `Φ`, relative to the stack of prestable curves over `B`. -/
@[blueprint "is_stable_map_square_obstruction_arrow"]
def IsStableMapSquareObstructionArrow {B : Scheme.{0}} (Y : Over B) [Smooth Y.hom] (n : ℕ)
    (curveDim : ℤ) (moduli : StackOver B)
    (Φ : moduli.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B))
    {base : StackOver S} (hN : IsDeligneMumford moduli.X) (hbase : IsAlgebraicStack base.X)
    (fl : StackInGroupoids.Hom moduli.X base.X)
    (E : RelativePerfectObstructionTheory fl hN hbase) : Prop :=
  let hB₀ := (schemeStack_isDeligneMumford B).isAlgebraicStack
  let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
  let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
  let pp : StackInGroupoids.Hom moduli.X BB.X :=
    Pseudofunctor.StrongTrans.vcomp Φ (sliceExtensionMap p₀)
  let qq : StackInGroupoids.Hom CC.X BB.X :=
    sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
  ∃ (D : StableMapRelativePOTData (U := twoFibreProductStack pp qq) Y.hom curveDim
        moduli pp qq (TauCeti.Stack.twoFiberProduct.fst pp qq)
        (TauCeti.Stack.twoFiberProduct.snd pp qq) (twoFibreProductComm pp qq)
        (fun _ F => IsMixedStableMapTargetMap Y n Φ p₀ mp F))
      (_ : D.b = BB.toBase)
      (hf : moduli.toBase = pp.vcomp D.b)
      (pres : RelativeDmCotangentPresentation moduli.toBase)
      (trans : StackCotangentTransitivityForComposite pp D.b D.hM D.hB hB₀
        D.pot.presentation (hf ▸ pres))
      (abs : StableMapAbsoluteObstructionTheory pp D.b moduli.toBase hf D.hM D.hB hB₀ D.pot
        pres trans)
      (j : DerivedCategory.Q.obj E.resolution ≅ abs.homotopyFiber.fiber)
      (e : StackInGroupoids.Hom base.X (schemeStack B))
      (_ : ∀ V, (e.app V).toFunctor.IsEquivalence)
      (he : moduli.toBase = fl.vcomp e)
      (trans₂ : StackCotangentTransitivityForComposite fl e hN hbase hB₀
        E.presentation (he ▸ pres)),
      have transport : ∀ {g g' : StackInGroupoids.Hom moduli.X (schemeStack B)}
          (eqn : g = g') (P : RelativeDmCotangentPresentation g),
          (eqn ▸ P : RelativeDmCotangentPresentation g').cotangentObject hN hB₀ =
            P.cotangentObject hN hB₀ := by
        intro g g' eqn P
        cases eqn
        rfl
      E.morphism = j.hom ≫ abs.morphism ≫ eqToHom (transport hf pres) ≫
        eqToHom (transport he pres).symm ≫
        relativeDmCotangentChangeBaseMap e _ trans₂.chartComparison hN hbase hB₀

end HodgeAtoms
