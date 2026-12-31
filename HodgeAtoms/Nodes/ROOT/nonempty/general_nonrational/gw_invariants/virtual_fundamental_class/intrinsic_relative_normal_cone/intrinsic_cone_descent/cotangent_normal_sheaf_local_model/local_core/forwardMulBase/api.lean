module
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardMulComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasOver.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasOver.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.atlasMaterialize.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarExtensionUnits
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTotal
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalModuleActionOfTotal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.quotientScalarAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinearModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardActionSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line_site.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardChartComparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarEquations
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

open HodgeAtoms.Cones
open TauCeti.Stack.twoFiberProduct (fst snd)
namespace HodgeAtoms.Stack
namespace CotangentLocal

set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


set_option backward.isDefEq.respectTransparency false in
/-- A vertical arrow of the conormal quotient acts by transport on
the bases of the corresponding quotient objects. -/
theorem chartScalarMul_verticalBase {U : Scheme.{0}} {E H : QuasicoherentSheaf U}
    (d : E ⟶ H) :
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationAction d
    let Q := conormalQuotientTotal d
    let Z := (conormalTranslationQuotient d).X.toSchPseudofunctor
    ∀ (T : Scheme.{0}) {x y : Z.obj ⟨op T⟩} (k : (⟨T,x⟩ : Z.CoGrothendieck) ⟶ ⟨T,y⟩) (_hk : k.base = 𝟙 T)
      (h : (Q.obj ⟨T,x⟩).base = (Q.obj ⟨T,y⟩).base),
      (Q.map k).base = eqToHom h := by
  let := conormalTranslationGrpObjAdapter H
  let := conormalTranslationAction d
  intro Q Z T x y k hk h
  let A := relativeSpecSymmetricAlgebraAddGrp U
  let R := quotientSlice (A.obj (op H)).X (A.obj (op E)).X
  have e := sliceExtensionTotalComparison_map_base_left R (x := ⟨T,x⟩) (y := ⟨T,y⟩) k
  apply Over.OverMorphism.ext
  rw [Over.eqToHom_left]
  apply (cancel_epi (eqToHom x.2.symm)).mp
  apply (cancel_mono (eqToHom y.2)).mp
  rw [Category.assoc]
  refine e.trans ?_
  rw [eqToHom_trans, eqToHom_trans]
  exact hk

set_option backward.isDefEq.respectTransparency false in
theorem quotientScalarCarrierLaws_mul {S B : Scheme.{0}} {Z : StackInGroupoids.{0}}
    {πZ : StackInGroupoids.Hom Z (schemeStack B)}
    {D : Type*} [Category* D] {P : Z.toSchPseudofunctor.CoGrothendieck ⥤ D}
    (h : B ⟶ S)
    (A : PointedContractingA1Action (schemeStack B) Z πZ (schemeStackMap h))
    (v : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
        P.obj x ⟶ P.obj ⟨x.base, (A.m x.base s).obj x.fiber⟩) (laws :
      quotientScalarCarrierLaws (P := P) h A v)
    (x : Z.toSchPseudofunctor.CoGrothendieck) (s t : Γ(x.base, ⊤)) :
    let W := Z.toSchPseudofunctor
    let y : W.CoGrothendieck := ⟨x.base, (A.m x.base t).obj x.fiber⟩
    let r : W.CoGrothendieck := ⟨x.base, (A.m x.base (s * t)).obj x.fiber⟩
    let w : W.CoGrothendieck := ⟨y.base, (A.m y.base s).obj y.fiber⟩
    ∀ k : r ⟶ w, k = (Pseudofunctor.CoGrothendieck.ι W x.base).map
      ((A.assocIso x.base s t).hom.app x.fiber) →
      v x (s * t) ≫ P.map k = v x t ≫ v y s := by
  intro W y r w k hk
  subst k
  exact laws.2 x s t

set_option backward.isDefEq.respectTransparency false in
theorem quotientSliceCarrier_unit {U B : Scheme.{0}} (ground : U ⟶ B)
    {R C₀ : Over U} [GrpObj R] [ModObj R C₀]
    {Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    (A : PointedContractingA1Action (schemeStack U) Z π (schemeStackMap ground))
    (Q : Z.toSchPseudofunctor.CoGrothendieck ⥤ (quotientSlice R C₀).CoGrothendieck)
    (unit : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
      (Q.obj x).fiber.E ⟶ (Q.obj ⟨x.base, (A.m x.base s).obj x.fiber⟩).fiber.E)
    (P : Z.toSchPseudofunctor.CoGrothendieck ⥤ Over U)
    (b : ∀ (z : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)),
        P.obj z ⟶ P.obj ⟨z.base,(A.m z.base s).obj z.fiber⟩)
    (eq : P = quotientSliceCarrierFunctor Q) (hb : HEq b unit)
    (z : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(z.base, ⊤)) :
    HEq (b z s) (unit z s) := by
  subst P
  exact heq_of_eq (congrFun (congrFun (eq_of_heq hb : b = unit) z) s)

theorem quotientSliceCarrier_comp {U : Scheme.{0}} {L C : Over U} [GrpObj L] [ModObj L C]
    {I : Type 1} [Category.{0} I]
    (Q : I ⥤ (quotientSlice L C).CoGrothendieck)
    (x y z v : I) (k : v ⟶ z)
    (a : (Q.obj x).fiber.E ⟶ (Q.obj y).fiber.E)
    (b : (Q.obj y).fiber.E ⟶ (Q.obj z).fiber.E)
    (c : (Q.obj x).fiber.E ⟶ (Q.obj v).fiber.E)
    (P : I ⥤ Over U) (e : P = quotientSliceCarrierFunctor Q)
    (i : P.obj x ⟶ P.obj y) (j : P.obj y ⟶ P.obj z) (l : P.obj x ⟶ P.obj v)
    (hi : HEq i a) (hj : HEq j b) (hl : HEq l c)
    (hw : l ≫ P.map k = i ≫ j) :
    c ≫ normalQuotientCarrierMap (Q.map k) = a ≫ b := by
  subst P
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hj
  obtain rfl := eq_of_heq hl
  exact hw

/-- Compare two paths on the base by transporting their endpoints
through the same isomorphisms of geometric tests. -/
theorem chartScalarMul_base {C D : Type*} [Category* C] [Category* D]
    (T : C ⥤ D) [T.Faithful] {x y z v : C} {X Y Z V : D}
    (a : y ≅ x) (b : z ≅ y) (c : v ≅ x) (k : v ⟶ z)
    (i : T.obj x ⟶ X) (j : T.obj y ⟶ Y) (l : T.obj z ⟶ Z) (m : T.obj v ⟶ V)
    [IsIso l] (p : Y = X) (q : Z = Y) (r : V = X)
    (ha : T.map a.hom ≫ i = j ≫ eqToHom p)
    (hb : T.map b.hom ≫ j = l ≫ eqToHom q)
    (hc : T.map c.hom ≫ i = m ≫ eqToHom r)
    (hk : T.map k ≫ l = m ≫ eqToHom (r.trans (q.trans p).symm)) :
    c.inv ≫ k = a.inv ≫ b.inv := by
  subst Y Z V
  simp only [eqToHom_refl, Category.comp_id] at ha hb hc hk
  apply T.map_injective
  apply (cancel_mono l).mp
  rw [T.map_comp, T.map_comp, Category.assoc, hk, ← hc, ← Category.assoc, ← T.map_comp,
    c.inv_hom_id, T.map_id, Category.id_comp, Category.assoc, ← hb,
    ← Category.assoc (T.map b.inv), ← T.map_comp, b.inv_hom_id, T.map_id, Category.id_comp,
    ← ha, ← Category.assoc, ← T.map_comp, a.inv_hom_id, T.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- A scalar transported to the chart by the site ring isomorphism
respects multiplication and restriction along a map over the geometric test. -/
theorem chartScalarMul_values {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite Base F) {U : Scheme.{0}}
    (q : AsSmall.{1} F.CoGrothendieck) (sameScheme : (AsSmall.down.obj q).base.left = U) :
    let O := site.structureSheafAsSmall.{0,1,1}
    let real := flatSlice_vectorModuleRealization F site q
    let tests := normalSheafChartTests F q sameScheme
    ∀ {T T' : Scheme.{0}} {x y : Over q} (a : y ⟶ x)
      {X Y : Over U} (p : Y = X) (i : tests.obj x ⟶ X) (j : tests.obj y ⟶ Y)
      (hx : X.left = T) (hy : Y.left = T') (et : T' = T)
      (r : Γ(T, ⊤) → O.obj.obj (op x.left)) (r' : Γ(T', ⊤) → O.obj.obj (op y.left)),
      tests.map a ≫ i = j ≫ eqToHom p →
      (∀ s, (real.choose.hom.app (op x) (r s)).down = (i.left ≫ eqToHom hx).appTop s) →
      (∀ s, (real.choose.hom.app (op y) (r' s)).down = (j.left ≫ eqToHom hy).appTop s) →
      ∀ s t, r (s * t) = r s * r t ∧ r' (et.symm ▸ s) = (O.over q).obj.map a.op (r s) := by
  intro O real tests T T' x y a X Y p i j hx hy et r r' ha hi hj s t
  cases et
  have e : (tests.map a).left ≫ (i.left ≫ eqToHom hx) = j.left ≫ eqToHom hy := by
    have h := congrArg (fun f => f.left) ha
    simp only [Over.comp_left, Over.eqToHom_left] at h
    rw [← Category.assoc, h, Category.assoc, eqToHom_trans]
  constructor
  · apply (ConcreteCategory.bijective_of_isIso (real.choose.hom.app (op x))).1
    rw [map_mul]
    apply ULift.ext
    exact (hi _).trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) (hi s).symm (hi t).symm))
  · apply (ConcreteCategory.bijective_of_isIso (real.choose.hom.app (op y))).1
    apply ULift.ext
    have hn := ConcreteCategory.congr_hom (real.choose.hom.naturality a.op) (r s)
    refine (hj s).trans (Eq.trans ?_ (congrArg ULift.down hn).symm)
    rw [← e, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← hi s]
    rfl

end CotangentLocal
end HodgeAtoms.Stack
