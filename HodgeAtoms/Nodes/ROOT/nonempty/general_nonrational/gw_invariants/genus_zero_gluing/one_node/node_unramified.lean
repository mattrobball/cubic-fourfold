module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_carries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension

public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic

import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stack_product_smooth
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.is_locally_of_finite_type_stack_of_fiberwiseEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_faith
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_lft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_rep

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The universal prestable curve of the theory `T`, over the complex numbers. -/
local notation "curves(" T ")" => (StackOver.mk (PrestableTheory.C T)
  (Pseudofunctor.StrongTrans.vcomp (PrestableTheory.q T) (StableMapRelativePOTData.b (PrestableTheory.theory T))) :
    StackOver (Spec (.of ℂ)))
/-- The curve over the stable maps, over the complex numbers. -/
local notation "curve(" U "," X ")" => (StackOver.mk (StableMapMarkedCotangentPresentation.U U)
  (Pseudofunctor.StrongTrans.vcomp (StableMapMarkedCotangentPresentation.π U) (StackOver.toBase X)) :
    StackOver (Spec (.of ℂ)))
/-- The node of the curves glued over `D`, as a map to the universal prestable curve. -/
local notation "node(" N "," γ "," T ")" => Pseudofunctor.StrongTrans.vcomp
  (Pseudofunctor.StrongTrans.vcomp (OneNodeFamily.s N) (OneNodeFamily.l N))
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (Over.Hom.left γ) (PrestableTheory.q T))

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β} {D : StackOver (Spec (.of ℂ))}
  {γ : StackOver.Hom D T.base} {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}

theorem oneNodePoint_unramified (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (alg : IsAlgebraicStack D.X) (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q))
    (gl : N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel) (m₂ := μ₂.toCurveStackModel) H) :
    IsRepresentableWith (HoldsViaSome @Unramified) node(N,γ,T) := by
  let {X Y : SchPseudofunctor.{0}} : Category (Pseudofunctor.StrongTrans X Y) := Bicategory.homCategory X Y
  let u : StackInGroupoids.Hom D.X T.C := node(N,γ,T)
  have hu : u.vcomp curves(T).toBase ≅ D.toBase := by
    let z := N.s.vcomp N.l
    have hz : z.vcomp (pulledCurves γ.left T.q) ≅ 𝟙 D.X.toSchPseudofunctor :=
      Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) N.s N.overL.symm ≪≫ N.sectionL.symm
    have c : u.vcomp T.q ≅ γ.left :=
      Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) z (twoFibreProductComm γ.left T.q).symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hz γ.left ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{0}) _
    exact (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c T.base.toBase ≪≫
      eqToIso (show γ.left.vcomp T.base.toBase = D.toBase from Over.w γ)
  let p : StackOver.Hom D curves(T) := Over.homMk u (hom_schemeStack_eq_of_iso hu)
  have ft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack D := by
    let A := T₁.base
    let B := T₂.base
    let S := Spec (CommRingCat.of ℂ)
    let pt : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S)⟩
    let fA : StackOver.Hom A pt := Over.homMk A.toBase (Category.comp_id _)
    let fB : StackOver.Hom B pt := Over.homMk B.toBase (Category.comp_id _)
    let P := StackOver.twoFibreProduct fA fB
    obtain ⟨θ, hθ⟩ := cart.exists_lift_isEquivalence
    let l : StackInGroupoids.Hom D.X P.X :=
      twoFibreProductLift.{0, 1} A.toBase B.toBase a₁.left a₂.left θ
    have hl : l.vcomp P.toBase = D.toBase := by
      apply hom_schemeStack_eq_of_iso
      exact (Bicategory.associator (B := SchPseudofunctor.{0}) l
        (TauCeti.Stack.twoFiberProduct.fst.{1,0} A.toBase B.toBase) A.toBase).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
          (twoFibreProductLift_fstIso.{0,1} A.toBase B.toBase a₁.left a₂.left θ) A.toBase ≪≫
        eqToIso (show a₁.left.vcomp A.toBase = D.toBase from Over.w a₁)
    refine isLocallyOfFiniteTypeStack_of_fiberwiseEquiv (X := D) (Y := P) (Over.homMk l hl) ?_ ?_
    · exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff l).mpr fun b => hθ (op b)
    have hs : IsSmoothOver P :=
      isSmoothOver_twoFibreProduct_point T₁.theory.hB_dim.2.1 T₂.theory.hB_dim.2.1
    obtain ⟨a, ha⟩ := hs
    refine (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff P).mpr
      ⟨twoFibreProduct_isAlgebraicStack A.toBase B.toBase T₁.theory.hB
        (schemeStack_isAlgebraicStack S) T₂.theory.hB, a, ?_⟩
    change Smooth (P.atlasStr a) at ha
    infer_instance
  refine ⟨D.X.isGroupoid, T.C.isGroupoid, fun Z t => ?_⟩
  obtain ⟨R⟩ := spaceRep_test_of_faithful u alg T.theory.hC
    (oneNodePoint_faithful μ μ₁ μ₂ cart H N) t
  exact ⟨R, spaceRep_unramified_of_lifts u (oneNodePoint_lifts μ μ₁ μ₂ cart H N)
    t R (spaceRep_test_lft (X := D) (Y := curves(T)) p ft T.theory.hC t R)⟩

end HodgeAtoms.Stack
