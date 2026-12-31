module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.FlatKResolution

@[expose] public noncomputable section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
variable (φ : RingedToposMorphism R S)
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
attribute [local instance] _root_.Child1

local notation "cochain" => ComplexShape.up ℤ
local notation "Lφ" => ringedToposTotalLeftPullback R S φ
local notation "Rφ" => unboundedTotalDirectImage φ
local notation "Fc" => Functor.mapHomologicalComplex (modulePullback R S φ) cochain
local notation "Gc" => Functor.mapHomologicalComplex (moduleDirectImage φ) cochain

set_option maxHeartbeats 1200000 in
/-- Compatibility with the ordinary module adjunction, in terms of the
cochain formulas on flat-term K-flat and K-injective replacements. -/
@[blueprint "ringed_topos_derived_adjunction_formula_predicate"]
def RingedToposDerivedAdjunctionResolutionFormulas
    (ordinary : modulePullback R S φ ⊣ moduleDirectImage φ) (adj : Lφ ⊣ Rφ) : Prop :=
    let ModR := SheafOfModules.{w} (ringCatSheaf R)
    let ModS := SheafOfModules.{w} (ringCatSheaf S)
    let QR := DerivedCategory.Q (C := ModR)
    let QS := DerivedCategory.Q (C := ModS)
    let WS := HomologicalComplex.quasiIso ModS cochain
    letI : (modulePullback R S φ).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
    let α := ringedToposPullbackCochainComparison R S φ
    let hReplace : ∀ X : CochainComplex ModS ℤ,
        ∃ (I : CochainComplex ModS ℤ) (i : X ⟶ I), QuasiIso i ∧ I.IsKInjective :=
      fun X => unbounded_k_injective_replacement D K (ringCatSheaf S) X
    letI : (Gc ⋙ QR).HasRightDerivedFunctor WS :=
      (hasRightDerived_of_kInjectiveReplacement φ hReplace).choose_spec
    let β : Gc ⋙ QR ⟶ QS ⋙ Rφ := (Gc ⋙ QR).totalRightDerivedUnit QS WS
    (∀ (X : CochainComplex ModR ℤ) (res : FlatKResolution.{w} (J := J) R X),
        letI := res.quasi_iso
        ∃ hDesc : IsIso (α.app res.P),
          letI : IsIso (α.app res.P) := hDesc
          ∃ etaChain : res.P ⟶ (Gc).obj ((Fc).obj res.P),
            (∀ n, etaChain.f n = ordinary.unit.app (res.P.X n)) ∧
            adj.unit.app (QR.obj X) =
              inv (QR.map res.toK) ≫ QR.map etaChain ≫
                β.app ((Fc).obj res.P) ≫
                (Rφ).map (inv (α.app res.P)) ≫
                (Rφ).map ((Lφ).map (QR.map res.toK))) ∧
    (∀ (Y : CochainComplex ModS ℤ)
        (I : CochainComplex ModS ℤ) (repl : Y ⟶ I)
        (hq : QuasiIso repl) (hk : I.IsKInjective),
        letI : QuasiIso repl := hq
        letI : I.IsKInjective := hk
        ∃ hRu : IsIso (β.app I),
          letI : IsIso (β.app I) := hRu
          ∃ epsChain : (Fc).obj ((Gc).obj I) ⟶ I,
            (∀ n, epsChain.f n = ordinary.counit.app (I.X n)) ∧
            adj.counit.app (QS.obj Y) =
              (Lφ).map ((Rφ).map (QS.map repl)) ≫
                (Lφ).map (inv (β.app I)) ≫
                α.app ((Gc).obj I) ≫
                QS.map epsChain ≫
                inv (QS.map repl)) ∧
    (∀ (X : CochainComplex ModR ℤ) (Y : CochainComplex ModS ℤ)
        (res : FlatKResolution.{w} (J := J) R X)
        (I : CochainComplex ModS ℤ) (repl : Y ⟶ I)
        (hq : QuasiIso repl) (hk : I.IsKInjective),
        letI := res.quasi_iso
        letI : QuasiIso repl := hq
        letI : I.IsKInjective := hk
        let leftOf (f : (Fc).obj res.P ⟶ I) : (Lφ).obj (QR.obj X) ⟶ QS.obj Y :=
          (Lφ).map (inv (QR.map res.toK)) ≫ α.app res.P ≫ QS.map f ≫
            inv (QS.map repl)
        let rightOf (g : res.P ⟶ (Gc).obj I) : QR.obj X ⟶ (Rφ).obj (QS.obj Y) :=
          inv (QR.map res.toK) ≫ QR.map g ≫ β.app I ≫
            (Rφ).map (inv (QS.map repl))
        (∀ α : (Fc).obj res.P ⟶ I,
            ∃ β : res.P ⟶ (Gc).obj I,
              (∀ n, β.f n =
                (ordinary.homEquiv (res.P.X n) (I.X n)) (α.f n)) ∧
              adj.homEquiv (QR.obj X) (QS.obj Y) (leftOf α) = rightOf β) ∧
          (∀ β : res.P ⟶ (Gc).obj I,
            ∃ α : (Fc).obj res.P ⟶ I,
              (∀ n, α.f n =
                (ordinary.homEquiv (res.P.X n) (I.X n)).symm (β.f n)) ∧
              adj.homEquiv (QR.obj X) (QS.obj Y) (leftOf α) = rightOf β) ∧
          (∀ f : (Lφ).obj (QR.obj X) ⟶ QS.obj Y, ∃ α : (Fc).obj res.P ⟶ I, f = leftOf α) ∧
          (∀ g : QR.obj X ⟶ (Rφ).obj (QS.obj Y), ∃ β : res.P ⟶ (Gc).obj I, g = rightOf β)) ∧
    (∀ {X X' : DerivedCategory ModR} {Y Y' : DerivedCategory ModS}
        (a : X ⟶ X') (b : Y ⟶ Y') (f : (Lφ).obj X' ⟶ Y),
        adj.homEquiv X Y' ((Lφ).map a ≫ f ≫ b) =
          a ≫ adj.homEquiv X' Y f ≫ (Rφ).map b)

end CategoryTheory.Sheaf
