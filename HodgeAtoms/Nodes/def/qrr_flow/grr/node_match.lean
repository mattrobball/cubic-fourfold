module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_proper
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.two_fibre_product_dm_finite_type
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
public section

open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)

/-- Matching two stable maps by evaluation gives a proper separated finite-type DM stack with agreeing marked values. -/
theorem qrrFlowGRRNodeMatch (A : SmoothProjectiveComplexVariety)
    (a b : ℕ) (d₁ d₂ : H₂(A)) (i : Fin a) (j : Fin b) :
    ∃ (U : StackOver B₀) (_ : IsSeparatedDMFiniteType U)
      (_ : dmFiniteTypeProperStacks.IsProperStack U)
      (x : StackOver.Hom U M(A,a,d₁)) (y : StackOver.Hom U M(A,b,d₂)),
      IsTwoCartesian x.left y.left ev(A,a,d₁,i) ev(A,b,d₂,j) ∧
      ∀ (T : Scheme.{0}) (q : U.X.toSchPseudofunctor.obj ⟨op T⟩),
        pt (yoneda.obj (schemePower A.over a).left)
          (((evaluationProductMorphism A a d₁).left.app ⟨op T⟩).toFunctor.obj
            ((x.left.app ⟨op T⟩).toFunctor.obj q)) ≫
          WidePullback.π (fun _ : Fin a => A.over.hom) i =
        pt (yoneda.obj (schemePower A.over b).left)
          (((evaluationProductMorphism A b d₂).left.app ⟨op T⟩).toFunctor.obj
            ((y.left.app ⟨op T⟩).toFunctor.obj q)) ≫
          WidePullback.π (fun _ : Fin b => A.over.hom) j := by
  have evHom (n : ℕ) (i : Fin n) (δ : H₂(A)) :
      ∃ f : StackOver.Hom M(A,n,δ) (schemeOverStack A.over), f.left = ev(A,n,δ,i) := by
    let l : schemePower A.over n ⟶ A.over :=
      Over.homMk (WidePullback.π (fun _ : Fin n => A.over.hom) i)
        (WidePullback.π_arrow (fun _ : Fin n => A.over.hom) i)
    have hl : (schemeStackMap l.left).vcomp (schemeStackMap A.over.hom) =
        schemeStackMap (schemePower A.over n).hom ≫ 𝟙 (schemeStack B₀) := by
      rw [← schemeStackMap_comp_eq, Category.comp_id, Over.w]
    let r : StackOver.Hom (schemeOverStack (schemePower A.over n)) (schemeOverStack A.over) :=
      ⟨schemeStackMap l.left, 𝟙 _, hl⟩
    exact ⟨show M(A,n,δ).toOver ⟶ (schemeOverStack A.over).toOver from
      evaluationProductMorphism A n δ ≫ r, rfl⟩
  obtain ⟨f,hf⟩ := evHom a i d₁
  obtain ⟨g,hg⟩ := evHom b j d₂
  have pA : IsProper A.over.hom := AlgebraicGeometry.IsProjective.isProper (h := A.projective)
  have hA : IsSeparatedDMFiniteType (schemeOverStack A.over) := schemeStackOver_dm_ft A.over
  let U := StackOver.twoFibreProduct f g
  let x := StackOver.twoFibreProductFst f g
  let y := StackOver.twoFibreProductSnd f g
  have hU : IsSeparatedDMFiniteType U := twoFibreProduct_dmFiniteType
    (stableMapDMRealization_dm A b d₂) hA (stableMapDMRealization_dm A a d₁) g f
  have cart : IsTwoCartesian x.left y.left ev(A,a,d₁,i) ev(A,b,d₂,j) := by
    rw [← hf, ← hg]
    exact stackTwoFibreProductCartesianCell_isTwoCartesian f.left g.left
  refine ⟨U, hU, (qrrFlowGRRMatchingProper A i j d₁ d₂ d₁ U hU x y cart x).1, x, y, cart, ?_⟩
  intro T q
  have e : @Iso (U.X.toSchPseudofunctor ⟶ (schemeStack A.over.left).toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (x.left.vcomp f.left) (y.left.vcomp g.left) :=
    twoFibreProductComm f.left g.left
  rw [hf, hg] at e
  rw [← pt_schemeStackMap_apply, ← pt_schemeStackMap_apply]
  exact congrArg (pt (yoneda.obj A.over.left))
    (eq_of_hom_schemeFibre ((e.hom.as.app ⟨op T⟩).toNatTrans.app q))

end HodgeAtoms
