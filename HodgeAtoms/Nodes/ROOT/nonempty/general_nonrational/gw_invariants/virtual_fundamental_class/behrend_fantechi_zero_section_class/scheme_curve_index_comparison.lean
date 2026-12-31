module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.adjunction_twist_evaluation
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.SchemeEtaleZariski

universe u w

attribute [local instance] etaleHasDerivedCategory

/-- The underived part of the index comparison uses only the module categories,
the pullback square and its right mate, and the evaluation of the dual. -/
def curveIndexEvaluationComparison
    {A B A' B' : Type*} [Category A] [Category B] [Category A'] [Category B']
    [MonoidalCategory A] [MonoidalClosed A] [MonoidalCategory A'] [HasZeroMorphisms A]
    {zPull : B ⥤ A} {zPush : A ⥤ B} (zAdj : zPull ⊣ zPush)
    {pull : B' ⥤ A'} {push : A' ⥤ B'} (adj : pull ⊣ push)
    {lD : A ⥤ A'} {rD : A' ⥤ A} (coeffAdj : lD ⊣ rD) [lD.Monoidal]
    {lB : B ⥤ B'} (square : zPull ⋙ lD ≅ lB ⋙ pull)
    (V' P' Pdual' W' H' F' : A')
    (ev' : P' ⊗ Pdual' ⟶ 𝟙_ A') (w' : V' ⊗ P' ≅ W')
    (ι' : H' ⟶ F') (e' : F' ⟶ V')
    (indexComparison :
      (S : ShortComplex A) → S.ShortExact →
        (lD.obj S.X₁ ⟶ H') → (lD.obj S.X₂ ⟶ F') → (lD.obj S.X₃ ⟶ V') → Prop) :
    Prop := by
  let Q' := push.obj W'
  refine ∃ hF : pull.obj Q' ⊗ Pdual' ≅ F', ?_
  let V := rD.obj V'
  let P := rD.obj P'
  let Pdual := (ihom P).obj (𝟙_ A)
  let ev := (ihom.ev P).app (𝟙_ A)
  let v := coeffAdj.counit.app V'
  let p := coeffAdj.counit.app P'
  let baseChange := mateEquiv zAdj adj square.inv
  let W := V ⊗ P
  let Q := zPush.obj W
  let F := zPull.obj Q ⊗ Pdual
  let e : F ⟶ V := HodgeAtoms.adjunctionTwistEvaluation zAdj V P
  refine IsIso v ∧ IsIso p ∧ IsIso ev ∧
    ∃ (w : lD.obj W ≅ W') (dual : lD.obj Pdual ≅ Pdual'),
      w.hom = (Functor.Monoidal.μIso lD V P).inv ≫ (v ⊗ₘ p) ≫ w'.hom ∧
      (Functor.Monoidal.μIso lD P Pdual).hom ≫ lD.map ev ≫
          (Functor.Monoidal.εIso lD).inv = (p ⊗ₘ dual.hom) ≫ ev' ∧ ?_
  let q : lB.obj Q ⟶ Q' := baseChange.app W ≫ push.map w.hom
  let f : lD.obj F ⟶ pull.obj Q' ⊗ Pdual' :=
    (Functor.Monoidal.μIso lD (zPull.obj Q) Pdual).inv ≫
      ((square.hom.app Q ≫ pull.map q) ⊗ₘ dual.hom)
  exact IsIso q ∧ IsIso f ∧
    f ≫ hF.hom ≫ e' = lD.map e ≫ v ∧
    ∃ (H : A) (ι : H ⟶ F) (zero : ι ≫ e = 0)
      (hExact : (ShortComplex.mk ι e zero).ShortExact)
      (h : lD.obj H ≅ H'),
      h.hom ≫ ι' = lD.map ι ≫ f ≫ hF.hom ∧
      indexComparison (ShortComplex.mk ι e zero) hExact h.hom (f ≫ hF.hom) v






end HodgeAtoms.SchemeEtaleZariski
