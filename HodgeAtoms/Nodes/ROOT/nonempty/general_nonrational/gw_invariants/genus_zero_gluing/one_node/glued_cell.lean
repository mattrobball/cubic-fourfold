module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_total_modification
import HodgeAtoms.Nodes.def.stack_layer.product_over_scheme.maps
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.universal_curve_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_product
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_value
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.restriction_cell
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model_comm_aux
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.fibres
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model_base_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model_ib_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model_total_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.coinduced_module.pull_to
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model_setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model_value

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The object `z` of `Q`, sent along `f`. -/
local notation "at(" f "," z ")" => (CoGrothendieck.map (Over.Hom.left f)).obj z

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β} {Q D : StackOver (Spec (.of ℂ))} {x : StackOver.Hom Q M(Y,n₁,β₁)}
  {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)} {q : StackOver.Hom Q D}
  {γ : StackOver.Hom D T.base} {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}

/-- Let `g` be glued from the stable maps `x` and `y` over `Q`, and let `H` glue the marked curves over
`D`. The identification `c` of the curve of `g` with the curve glued by `H` is the one of the two gluings
if it matches the inclusions of the two pieces, for the identifications `e₁` and `e₂` of the pieces. -/
structure IsGluedCell (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (e₁ : Cell(Q.X, T₁.B; x.left.vcomp T₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, T₂.B; y.left.vcomp T₂.p, q.left.vcomp a₂.left))
    (c : Cell(Q.X, T.B; g.left.vcomp T.p, q.left.vcomp γ.left)) : Prop where
  left : ∀ z : CoGrothendieck Q.X.toSchPseudofunctor,
    (μ₁.total at(x,z)).inv ≫ (μ₁.familyMap ((e₁.hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber)).hom ≫
        (H.glue at(q,z)).left.left.hom =
      yoneda.map (G.glue z).left ≫ (μ.total at(g,z)).inv ≫
        (μ.familyMap ((c.hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber)).hom
  right : ∀ z : CoGrothendieck Q.X.toSchPseudofunctor,
    (μ₂.total at(y,z)).inv ≫ (μ₂.familyMap ((e₂.hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber)).hom ≫
        (H.glue at(q,z)).right.left.hom =
      yoneda.map (G.glue z).right ≫ (μ.total at(g,z)).inv ≫
        (μ.familyMap ((c.hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber)).hom

/-- **The curves of the glued stable maps are the glued curves.** Two gluings of the same curves at the
same marks agree, so the curve of the stable map glued from `x` and `y` is the curve glued over `D`. -/
theorem exists_gluedCell (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (e₁ : Cell(Q.X, T₁.B; x.left.vcomp T₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, T₂.B; y.left.vcomp T₂.p, q.left.vcomp a₂.left)) :
    ∃ c : Cell(Q.X, T.B; g.left.vcomp T.p, q.left.vcomp γ.left), IsGluedCell μ μ₁ μ₂ G H e₁ e₂ c := by
  obtain ⟨J, hj⟩ := gluedCellOfMaps μ μ₁ μ₂ G
  let α := (Bicategory.associator (B := SchPseudofunctor.{0}) x.left T₁.p μ₁.b).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e₁ μ₁.b ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) q.left a₁.left μ₁.b
  let δ := (Bicategory.associator (B := SchPseudofunctor.{0}) y.left T₂.p μ₂.b).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e₂ μ₂.b ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) q.left a₂.left μ₂.b
  obtain ⟨K,hk⟩ := gluedCellTransport q.left H α.hom δ.hom
  obtain ⟨ε,hε⟩ := J.unique K
  obtain ⟨hs⟩ := T.theory.valid.2.2.1
  have eg : Cell(Q.X, schemeStack (Spec (.of ℂ)); g.left.vcomp M(Y,k,β).toBase, Q.toBase) :=
    eqToIso (Over.w g)
  have eq : Cell(Q.X, schemeStack (Spec (.of ℂ)); q.left.vcomp D.toBase, Q.toBase) :=
    eqToIso (Over.w q)
  have er : Cell(D.X, schemeStack (Spec (.of ℂ)); γ.left.vcomp T.theory.b, D.toBase) :=
    eqToIso (Over.w γ)
  obtain ⟨c,hc⟩ := gluedCellLift μ.b T.theory.b μ.base_equiv g.left T.p q.left γ.left ε
    ⟨Bicategory.associator (B := SchPseudofunctor.{0}) g.left T.p T.theory.b ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g.left hs ≪≫
      eg ≪≫ eq.symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) q.left er.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) q.left γ.left T.theory.b).symm⟩
  refine ⟨c, ⟨fun z => ?_, fun z => ?_⟩⟩
  · exact gluedCellCompare (J.glue z).left (H.glue at(q,z)).left (μ₁.total at(x,z))
      (μ.total at(g,z)) (G.glue z).left _ _ _ _ (hj z).1 ((hε z).1.trans (hk z).1)
      ((Category.id_comp _).trans (Category.comp_id _)) (hc _ _)
  · exact gluedCellCompare (J.glue z).right (H.glue at(q,z)).right (μ₂.total at(y,z))
      (μ.total at(g,z)) (G.glue z).right _ _ _ _ (hj z).2 ((hε z).2.trans (hk z).2)
      ((Category.id_comp _).trans (Category.comp_id _)) (hc _ _)

/-- **Gluing the universal curves.** Over a stack `D` with maps to the stacks of prestable curves of the
two pieces, the two universal curves glued at the marks `i₁` and `i₂` give a map from `D` to the stack of
prestable curves with the remaining marks. -/
theorem exists_gluedBase (i₁ : Fin n₁) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k)
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (a₁ : StackOver.Hom D T₁.base) (a₂ : StackOver.Hom D T₂.base) :
    ∃ γ : StackOver.Hom D T.base, Nonempty (OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b)) := by
  classical
  obtain ⟨u, ⟨G⟩⟩ := oneNode_curveMap i₁ i₂ e (F := D.X.toSchPseudofunctor)
    (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
  obtain ⟨l, ⟨hl⟩, ⟨hs⟩⟩ := exists_hom_of_product_over_scheme μ.b T.theory.b μ.base_equiv u D.toBase
  let γ : StackOver.Hom D T.base := Over.homMk l (hom_schemeStack_eq_of_iso (X := D.X) hs)
  let ψ (z : CoGrothendieck D.X.toSchPseudofunctor) :=
    (CoGrothendieck.ι (markedCurveStack.{0} k) z.base).map
      ((hl.inv.as.app ⟨op z.base⟩).toNatTrans.app z.fiber)
  choose r rl rr using fun z => (G.glue z).exists_transport (ψ z) rfl
  have nat {z w : CoGrothendieck D.X.toSchPseudofunctor} (f : z ⟶ w) :
      HodgeAtoms.markedCurveTotalMap (ψ z) ≫ HodgeAtoms.markedCurveTotalMap
          ((CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp l μ.b)).map f) =
        HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map u).map f) ≫
          HodgeAtoms.markedCurveTotalMap (ψ w) := by
    have h := congrArg HodgeAtoms.markedCurveTotalMap
      (coGrothendieck_map_modification_naturality _ _ hl.inv f)
    rw [HodgeAtoms.markedCurveTotalMap_comp, HodgeAtoms.markedCurveTotalMap_comp] at h
    exact h.symm
  refine ⟨γ, ⟨⟨r, fun {z w} f => ?_, fun {z w} f => ?_⟩⟩⟩
  · rw [rl z, rl w, Category.assoc]
    exact (congrArg ((G.glue z).left.left.hom ≫ ·) (nat f)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (G.left_comm f)).trans (Category.assoc _ _ _)))
  · rw [rr z, rr w, Category.assoc]
    exact (congrArg ((G.glue z).right.left.hom ≫ ·) (nat f)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (G.right_comm f)).trans (Category.assoc _ _ _)))

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

/-- **The curves of the theory.** The stack of prestable curves in the obstruction theory of the stable
maps classifies marked curves over `ℂ`, and the universal map is the evaluation of the stable maps. -/
theorem PrestableTheory.exists_curveModel (T : PrestableTheory Y k β) : Nonempty T.CurveModel := by
  classical
  let S : Scheme.{0} := Spec (.of ℂ)
  let U : ∀ {D E : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y k β).X D →
      StackInGroupoids.Hom E D → Prop :=
    fun {D E} p q => D = T.B ∧ E = T.C ∧ HEq p T.p ∧ HEq q T.q
  have hU : U T.p T.q := ⟨rfl, rfl, HEq.rfl, HEq.rfl⟩
  have hsq := T.universal U hU
  rw [stableMapUniversalSquareWith_eq] at hsq
  obtain ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve, ib, ip, iq, hData⟩ := hsq
  obtain ⟨hiM, hiB, hiC, -, -, -, -, -, -, -, htail⟩ := hData
  obtain ⟨hcomp, hUcan⟩ := htail
  obtain ⟨hB_eq, hC_eq, hp_heq, hq_heq⟩ := hUcan
  obtain ⟨b₂, c₂, e₂, hb₂, hc₂, ⟨ib₂⟩, ⟨ic₂⟩⟩ :=
    curveModelExistsUniversalCurveProduct k S hiB hiC
  obtain ⟨hmq⟩ := sliceInclusion_mapIso ((universalPrestableCurve.{0} k).projectionOver S) hiC hiB
  obtain ⟨hqiso⟩ := nonempty_iso_of_sliceInclusion_restriction hiC
    (g₁ := q) (g₂ := sliceExtensionMap ((universalPrestableCurve.{0} k).projectionOver S))
    ⟨iq ≪≫ hmq.symm⟩
  have comm₂ := Bicategory.whiskerRightIso hqiso b₂ ≪≫ e₂
  have hBeq : sliceExtension (prestableCurveStack k S) = T.B.toSchPseudofunctor :=
    (StackOver.ofSlice_toSchPseudofunctor hBG hBS).symm.trans
      (congrArg StackInGroupoids.toSchPseudofunctor hB_eq)
  have hCeq : sliceExtension ((universalPrestableCurve.{0} k).over S) = T.C.toSchPseudofunctor :=
    (StackOver.ofSlice_toSchPseudofunctor hCG hCS).symm.trans
      (congrArg StackInGroupoids.toSchPseudofunctor hC_eq)
  let bT : T.B.toSchPseudofunctor ⟶ markedCurveStack.{0} k :=
    cast (congrArg (fun P : SchPseudofunctor.{0} => P ⟶ markedCurveStack.{0} k) hBeq) b₂
  let cT : T.C.toSchPseudofunctor ⟶ curvePseudofunctor.{0} k :=
    cast (Eq.trans (congrArg (fun P : SchPseudofunctor.{0} =>
      P ⟶ (universalPrestableCurve.{0} k).data.curve) hCeq)
      (congrArg (fun P : SchPseudofunctor.{0} => T.C.toSchPseudofunctor ⟶ P)
        (universalPrestableCurve.{0} k).data.curve_isCurve)) c₂
  have hb_heq : HEq b₂ bT := (castHeq_hom₁_aux hBeq b₂).symm
  have hc_heq : HEq c₂ cT :=
    (castHeq_hom₁_aux hCeq c₂).symm.trans
      (castHeq_homZ_aux (universalPrestableCurve.{0} k).data.curve_isCurve _).symm
  have commT : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := T.C.toSchPseudofunctor) (G := markedCurveStack.{0} k))
      (Pseudofunctor.StrongTrans.vcomp T.q bT)
      (Pseudofunctor.StrongTrans.vcomp cT (projection.{0} k)) := by
    exact Classical.choice (curveModelCommAux T (hBG := hBG) (hBS := hBS) (hCG := hCG)
      (hCS := hCS) hBeq hCeq q hq_heq hb_heq hc_heq comm₂)
  letI := degreeStableMapProperty_isClosed Y k β
  choose g u₀ e_obj e_mp hcurve hbase hmark using
    curveModelTotalSetup T mp hiM hp_heq hb_heq hBeq ip ib₂
  let totalIso : ∀ z : CoGrothendieck (stableMapDMRealization Y k β).X.toSchPseudofunctor,
      (familyOf (fib[bT,⟨op z.base⟩].obj (fib[T.p,⟨op z.base⟩].obj z.fiber))).space.left.obj ≅
        yoneda.obj ((stableMapCurve Y k β).obj z) :=
    fun z => curveModelSpaceIsoOfIso (e_obj z) ≪≫
      (curveModelSpaceIsoOfFamiliesIso (e_mp z) ≪≫
        eqToIso (congrArg yoneda.obj (hcurve z)))
  have totalBase : ∀ z : CoGrothendieck (stableMapDMRealization Y k β).X.toSchPseudofunctor,
      (totalIso z).hom ≫ yoneda.map (stableMapCurveBase z) =
        (familyOf (fib[bT,⟨op z.base⟩].obj (fib[T.p,⟨op z.base⟩].obj z.fiber))).space.hom.hom :=
    fun z => curveModelTotalBaseAux T z (e_obj z) (e_mp z) (hcurve z) (hbase z)
  have totalMark : ∀ (z : CoGrothendieck (stableMapDMRealization Y k β).X.toSchPseudofunctor)
      (j : Fin k),
      ((familyOf (fib[bT,⟨op z.base⟩].obj (fib[T.p,⟨op z.base⟩].obj z.fiber))).marking j).hom ≫
        (totalIso z).hom = yoneda.map (stableMapCurveMark j z).1 :=
    fun z j => curveModelTotalMarkAux T z (e_obj z) (e_mp z) (hcurve z) (hmark z) j
  let m : CurveStackModel k T.q T.theory.b := {
    b := bT
    c := cT
    comm := commT
    base_equiv := curveModelBaseEquivAux (hBG := hBG) (hBS := hBS) (hCG := hCG) (hCS := hCS) T hiB hiC iq hBeq hCeq hB_eq hq_heq hb_heq hb₂
    curve_equiv := curveModelCurveEquivAux T hCeq hc_heq hc₂
  }
  exact curveModelValueAux T m hiC ic₂ hc_heq hCeq totalIso totalBase totalMark

end HodgeAtoms.Stack
