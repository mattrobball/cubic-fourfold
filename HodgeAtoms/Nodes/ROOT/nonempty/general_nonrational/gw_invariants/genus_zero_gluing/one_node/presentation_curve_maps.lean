module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.presentation_point
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.map_eq.api
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
namespace HodgeAtoms
open Stack Pseudofunctor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}

/-- The slice extension total comparison sends the cartesian lift of a strict fibre object
`mk g η` along `φ` to the cartesian lift of `η` along the slice arrow of `φ`. -/
theorem presentationPoints_sliceCartesianLift :
    letI := degreeStableMapProperty_isClosed Y n β;
    ∀ {T T' : Scheme.{0}} (φ : T ⟶ T') (g : T' ⟶ Spec (.of ℂ))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩),
      (sliceExtensionTotalComparison ((degreeStableMapProperty Y n β).fullsubcategory)).map
        (Pseudofunctor.CoGrothendieck.cartesianLift
          (F := sliceExtension ((degreeStableMapProperty Y n β).fullsubcategory))
          (SliceExtension.mk g η) φ) =
        Pseudofunctor.CoGrothendieck.cartesianLift η
          (Over.homMk φ rfl : Over.mk (φ ≫ g) ⟶ Over.mk g) := by
  letI := degreeStableMapProperty_isClosed Y n β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  intro T T' φ g η
  have eqToHom_self : ∀ {X : Pseudofunctor.CoGrothendieck M₀} (h : X = X),
      eqToHom h = 𝟙 X := fun h => by cases h; rfl
  rw [sliceExtensionTotalComparison_map_eq]
  have hf1 : (Pseudofunctor.CoGrothendieck.cartesianLift (F := sliceExtension M₀)
      (SliceExtension.mk g η) φ).fiber.1 = 𝟙 _ := by
    show eqToHom (X := (((sliceExtension M₀).map φ.op.toLoc).toFunctor.obj
      (SliceExtension.mk g η)).1) rfl = 𝟙 _
    apply eqToHom_self
  rw [hf1, Category.id_comp]
  exact rfl

/-- The naturality comparison of the inclusion of the degree substack at a slice arrow
induces the identity on source curves. -/
theorem presentationPoints_natHom_id :
    letI := degreeStableMapProperty_isClosed Y n β;
    ∀ {T T' : Scheme.{0}} (φ : T ⟶ T') (g : T' ⟶ Spec (.of ℂ))
      (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩),
      ((((degreeStableMapProperty Y n β).ι).naturality
        (Over.homMk φ rfl : Over.mk (φ ≫ g) ⟶ Over.mk g).op.toLoc).hom.toNatTrans.app
          η).iso.hom.hom.curve.hom = 𝟙 _ := by
  letI := degreeStableMapProperty_isClosed Y n β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  let ιdeg : M₀ ⟶ markedMapSlicePseudofunctor Y.structureMap n :=
    (degreeStableMapProperty Y n β).ι
  intro T T' φ g η
  have key : ∀ {X : Scheme.{0}} (h : X = X), eqToHom h = 𝟙 X :=
    fun h => by cases h; rfl
  show @eqToHom Scheme.{0} _ _ _ rfl = 𝟙 _
  apply key

/-- The curve map on a vertical arrow is its map on the fibre. -/
theorem qrrFlowGRRVerticalCurve :
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let M := (stableMapDMRealization Y n β).X.toSchPseudofunctor
    let C := stableMapFamily Y n β
    ∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
      (η₁ η₂ : M₀.obj ⟨op (Over.mk g)⟩) (θ : η₁ ⟶ η₂),
      markedMapCurveMap (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map
        ((inclFibre (F := M₀) T g).map θ))) =
        θ.hom.iso.hom.hom.curve.hom := by
  letI := degreeStableMapProperty_isClosed Y n β
  intro M₀ M C
  let ιdeg : M₀ ⟶ markedMapSlicePseudofunctor Y.structureMap n :=
    (degreeStableMapProperty Y n β).ι
  intro T g η₁ η₂ θ
  have step1 : (sliceExtensionTotalComparison M₀).map
      ((Pseudofunctor.CoGrothendieck.ι M T).map ((inclFibre (F := M₀) T g).map θ)) =
      (Pseudofunctor.CoGrothendieck.ι M₀ (Over.mk g)).map θ :=
    sliceExtensionTotalComparison_map_vertical M₀ ((inclFibre (F := M₀) T g).map θ)
  have step2 : C.map ((Pseudofunctor.CoGrothendieck.ι M T).map
      ((inclFibre (F := M₀) T g).map θ)) =
      (Pseudofunctor.CoGrothendieck.ι (markedMapSlicePseudofunctor Y.structureMap n)
        (Over.mk g)).map ((ιdeg.app ⟨op (Over.mk g)⟩).toFunctor.map θ) := by
    show (Pseudofunctor.CoGrothendieck.map ιdeg).map _ = _
    rw [step1]
    exact cgMap_ι_map ιdeg θ
  rw [step2, markedMapCurveMap_eq]
  have hid : ((markedMapPullId Y.structureMap n (Over.mk g)).inv.app
      ((ιdeg.app ⟨op (Over.mk g)⟩).toFunctor.obj η₂)).iso.hom.hom.curve.hom ≫
      pullback.fst η₂.obj.of.obj.curve.toBase (𝟙 T) = 𝟙 _ := by
    have h := markedMapCurveMap_id (⟨Over.mk g,
      (ιdeg.app ⟨op (Over.mk g)⟩).toFunctor.obj η₂⟩ :
      Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor Y.structureMap n))
    rw [markedMapCurveMap_eq] at h
    exact h
  have hfib : ((Pseudofunctor.CoGrothendieck.ι
      (markedMapSlicePseudofunctor Y.structureMap n) (Over.mk g)).map
      ((ιdeg.app ⟨op (Over.mk g)⟩).toFunctor.map θ)).fiber.iso.hom.hom.curve.hom =
      θ.hom.iso.hom.hom.curve.hom ≫
        ((markedMapPullId Y.structureMap n (Over.mk g)).inv.app
          ((ιdeg.app ⟨op (Over.mk g)⟩).toFunctor.obj η₂)).iso.hom.hom.curve.hom := rfl
  rw [hfib, Category.assoc]
  exact (congrArg (θ.hom.iso.hom.hom.curve.hom ≫ ·) hid).trans (Category.comp_id _)

/-- The cartesian lift over a strict slice object induces the pullback projection. -/
theorem presentationPoints_curveMap_inclCartesianLift :
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let M := (stableMapDMRealization Y n β).X.toSchPseudofunctor
    let C := stableMapFamily Y n β
    ∀ {T T' : Scheme.{0}} (φ : T ⟶ T') (g : T' ⟶ Spec (.of ℂ))
      (η : M₀.obj ⟨op (Over.mk g)⟩),
markedMapCurveMap (C.map (Pseudofunctor.CoGrothendieck.cartesianLift
        ((inclFibre (F := M₀) T' g).obj η) φ)) =
        pullback.fst η.obj.of.obj.curve.toBase φ := by
  letI := degreeStableMapProperty_isClosed Y n β
  intro M₀ M C
  let ιdeg : M₀ ⟶ markedMapSlicePseudofunctor Y.structureMap n :=
    (degreeStableMapProperty Y n β).ι
  intro T T' φ g η
  have hsc : (sliceExtensionTotalComparison M₀).map
      (Pseudofunctor.CoGrothendieck.cartesianLift ((inclFibre (F := M₀) T' g).obj η) φ) =
      Pseudofunctor.CoGrothendieck.cartesianLift η
        (Over.homMk φ rfl : Over.mk (φ ≫ g) ⟶ Over.mk g) :=
    presentationPoints_sliceCartesianLift φ g η
  have hm : C.map (CoGrothendieck.cartesianLift
      ((inclFibre (F := M₀) T' g).obj η) φ) =
      (CoGrothendieck.map ιdeg).map (CoGrothendieck.cartesianLift η
        (Over.homMk φ rfl : Over.mk (φ ≫ g) ⟶ Over.mk g)) :=
    congrArg (CoGrothendieck.map ιdeg).map hsc
  rw [hm, markedMapCurveMap_eq, CoGrothendieck.map_map_cartesianLift_fiber]
  exact (congrArg (· ≫ pullback.fst η.obj.of.obj.curve.toBase φ)
    (presentationPoints_natHom_id φ g η)).trans (Category.id_comp _)

end HodgeAtoms
