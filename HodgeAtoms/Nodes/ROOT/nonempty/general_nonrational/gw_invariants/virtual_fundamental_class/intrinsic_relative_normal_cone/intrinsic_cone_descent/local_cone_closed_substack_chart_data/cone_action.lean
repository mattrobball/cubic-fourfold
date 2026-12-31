module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_scalar_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.model_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.cone_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_local_lift
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.schemeStackObj
import HodgeAtoms.Nodes.«def».stack_layer.generate_singleton_mem_fppf

public section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A closed substack of a chart quotient whose atlas points are the points of the normal cone
contains the zero section and is stable under scaling. -/
theorem CotangentNormalSheafCharts.HasScalarPresentation.coneSubstack_invariant
    {Base : Scheme.{0}} {X S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} {pX : StackInGroupoids.Hom X (schemeStack Base)}
    {model : CotangentNormalSheafCharts p pX} {c : RelativeConeEmbeddingChart p}
    (h : model.HasScalarPresentation c) (V : ClosedSubstack (model.quotient c).X)
    (hV : letI := c.isClosedImmersion
      let I : QuasicoherentSheaf c.U := ⟨(Scheme.Hom.conormal c.i).obj, model.conormalQC c⟩
      let cone := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op I)).X
      let iCone : Over.mk c.i.normalConeToBase ⟶
          (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).obj
            ((relativeSpec c.U).obj (op ((symmetricAlgebra c.U).obj c.i.conormal))) :=
        (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).map c.i.normalConeToNormalSheafOver
      let iC : c.i.normalCone ⟶ cone.left := iCone.left
      ∀ (T : Scheme.{0}) (t : T ⟶ cone.left),
        V.objects.prop ⟨op T⟩
            (((model.atlas c).app ⟨op T⟩).toFunctor.obj ⟨⟨t⟩⟩) ↔
          ∃ z : T ⟶ c.i.normalCone, z ≫ iC = t) :
    (∀ (T : Scheme.{0}) (x : (schemeStack c.U).toSchPseudofunctor.obj ⟨op T⟩),
      V.objects.prop ⟨op T⟩
        ((((model.quotientAction c).zeroSection.app ⟨op T⟩).toFunctor).obj x)) ∧
    (∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : (model.quotient c).X.toSchPseudofunctor.obj ⟨op T⟩),
      V.objects.prop ⟨op T⟩ z →
        V.objects.prop ⟨op T⟩ (((model.quotientAction c).m T s).obj z)) := by
  let := c.isClosedImmersion
  let I : QuasicoherentSheaf c.U := ⟨(Scheme.Hom.conormal c.i).obj, model.conormalQC c⟩
  let cone := ((relativeSpecSymmetricAlgebraAddGrp c.U).obj (op I)).X
  let iCone : Over.mk c.i.normalConeToBase ⟶ cone :=
    (MorphismProperty.Over.forget @IsAffineHom ⊤ c.U).map c.i.normalConeToNormalSheafOver
  obtain ⟨hsm, hsur, hscale, hzero⟩ := h.atlas_facts
  have : V.objects.IsClosedUnderMapObj := V.isClosedUnderMapObj
  have : V.objects.IsClosedUnderIsomorphisms := V.isClosedUnderIsomorphisms
  have hiso : ∀ (T : Scheme.{0}) {x y : (model.quotient c).X.toSchPseudofunctor.obj ⟨op T⟩}
      (_ : x ≅ y), V.objects.prop ⟨op T⟩ x → V.objects.prop ⟨op T⟩ y :=
    fun T x y e hx => (V.objects.prop ⟨op T⟩).prop_of_iso e hx
  constructor
  · intro T x
    let T₀ : Over c.U := Over.mk (schemeStackObj x)
    obtain ⟨z₀, hz₀, ⟨e⟩⟩ := hzero T₀
    obtain ⟨z, hz⟩ := exists_normalCone_vertex_point c.i T₀
    have hzz : z₀ = z ≫ iCone :=
      (relativeSpecSymmetricAlgebraPullbackHomEquiv I T₀).injective (hz₀.trans hz.symm)
    have h1 := (hV T z₀.left).2 ⟨z.left, by rw [hzz]; rfl⟩
    exact hiso T e.symm h1
  · intro T s z hz
    let F := (model.quotient c).X.toSchPseudofunctor
    let t := (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv T
      (model.quotient c).X).inverse.obj z
    let A : SmoothAtlas F := ⟨cone.left, model.atlas c, hsm, hsur⟩
    obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing
      ({T} : Set Scheme.{0})
    obtain ⟨T', e, s₁, -, he, hes, ⟨i₁⟩⟩ :=
      StacksBridge.exists_etale_local_lift_atlas B A (hB T rfl) t
    have hcounit : (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ ≅ z :=
      (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv T
        (model.quotient c).X).counitIso.app z
    have hid : ((schemeStack T).toSchPseudofunctor.map e.op.toLoc).toFunctor.obj ⟨⟨𝟙 T⟩⟩ =
        (show (schemeStack T).toSchPseudofunctor.obj ⟨op T'⟩ from ⟨⟨e⟩⟩) :=
      congrArg (fun k : T' ⟶ T =>
        (show (schemeStack T).toSchPseudofunctor.obj ⟨op T'⟩ from ⟨⟨k⟩⟩)) (Category.comp_id e)
    let i₀ : (F.map e.op.toLoc).toFunctor.obj z ≅
        ((model.atlas c).app ⟨op T'⟩).toFunctor.obj ⟨⟨s₁⟩⟩ :=
      (F.map e.op.toLoc).toFunctor.mapIso hcounit.symm ≪≫
        ((Cat.Hom.toNatIso (t.naturality e.op.toLoc)).app ⟨⟨𝟙 T⟩⟩).symm ≪≫
        (t.app ⟨op T'⟩).toFunctor.mapIso (eqToIso hid) ≪≫ i₁
    have h1 := hiso T' i₀ (V.isClosedUnderMapObj.map_obj hz e.op.toLoc)
    obtain ⟨w, hw⟩ := (hV T' s₁).1 h1
    let T₀ : Over c.U := Over.mk (s₁ ≫ cone.hom)
    let t' : T₀ ⟶ cone := Over.homMk s₁ rfl
    let z'' : T₀ ⟶ Over.mk c.i.normalConeToBase := Over.homMk w (by
      change w ≫ c.i.normalConeToBase = s₁ ≫ cone.hom
      rw [← hw]
      exact (congrArg (w ≫ ·) (Over.w iCone).symm).trans (Category.assoc _ _ _).symm)
    have hz'' : z'' ≫ iCone = t' := Over.OverMorphism.ext hw
    let s' : Γ(T₀.left, ⊤) := e.appTop s
    obtain ⟨scaled, hform, ⟨iS⟩⟩ := hscale T₀ s' t'
    obtain ⟨z₃, h₃⟩ := exists_normalCone_scaled_point c.i T₀ s' z''
    have hsc : scaled = z₃ ≫ iCone :=
      (relativeSpecSymmetricAlgebraPullbackHomEquiv I T₀).injective (by
        rw [hform, ← hz'']
        exact h₃.symm)
    have h2 := (hV T' scaled.left).2 ⟨z₃.left, by rw [hsc]; rfl⟩
    have h3 := hiso T' iS.symm h2
    have h4 := hiso T' (((model.quotientAction c).m T' (e.appTop s)).mapIso i₀.symm) h3
    have h5 : V.objects.prop ⟨op T'⟩ ((F.map e.op.toLoc).toFunctor.obj
        (((model.quotientAction c).m T s).obj z)) := by
      have : IsGroupoid (F.obj ⟨op T'⟩) := (model.quotient c).X.isGroupoid T'
      let φ := scalarActionPullbackAt (model.quotient c).toBase
        (schemeStackMap (model.ground c)) (model.quotientAction c).action e s
        ((model.quotientAction c).restrictSection e s) z
      have : IsIso (show ((model.quotientAction c).m T' (e.appTop s)).obj
          ((F.map e.op.toLoc).toFunctor.obj z) ⟶
          (F.map e.op.toLoc).toFunctor.obj (((model.quotientAction c).m T s).obj z) from φ) :=
        IsGroupoid.all_isIso _
      exact hiso T' (asIso (show ((model.quotientAction c).m T' (e.appTop s)).obj
          ((F.map e.op.toLoc).toFunctor.obj z) ⟶
          (F.map e.op.toLoc).toFunctor.obj (((model.quotientAction c).m T s).obj z) from φ)) h4
    have hloc : HodgeAtoms.SmoothArtin.IsLocalObjectProperty Scheme.fppfTopology V.objects :=
      (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff (J := Scheme.fppfTopology) (F := F)
        (fun W => (model.quotient c).X.isGroupoid W.unop) V.objects).1 V.isStack
    have : Etale e := he
    have : Surjective e := hes
    refine hloc (((model.quotientAction c).m T s).obj z) _
      (generate_singleton_mem_fppf e) ?_
    rintro W f ⟨_, a, _, ⟨⟩, rfl⟩
    have h6 := V.isClosedUnderMapObj.map_obj h5 a.op.toLoc
    exact (V.objects.prop ⟨op W⟩).prop_of_iso
      ((Cat.Hom.toNatIso (F.mapComp e.op.toLoc a.op.toLoc)).app _).symm h6

end HodgeAtoms.Stack
