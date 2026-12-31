module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_bundle
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_differential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.ambient
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.moving_linearization
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.moving
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.chart_cell_loop
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order.fixed_of_chart_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.chart_point_factor
import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps_public.toOriginalOver.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.fibre_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.slice_lift
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.isogeny_presheaf.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_image.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.equivariant_rigidity

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
/-- The split torus of rank `r` over `R`. -/
local notation "Tor(" R ", " r ")" => splitTorusOver (Spec (CommRingCat.of R)) (ULift (Fin r))

/-- The conormal module of the fixed stack is the moving part of the restricted differentials of `X`,
for the linearizations given by the action of the one-dimensional split torus. -/
theorem TorusObstructionFixedData.coherentConormal_isMoving {k : Type u} [Field k]
    (D : TorusObstructionFixedData k) :
    let F := D.inclusion.stack
    let X := D.ambient.stack
    let hF := D.inclusion.isDM.1
    let hX := D.ambient.isDM.1
    let A := D.ambient.action.restrictGroup (yonedaGrp.map (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom)
    let α := restrictTrivialEquivariant (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom F X D.ambient.action D.inclusion.equivariant
    let i : StackOver.Hom (OnBase F) (OnBase X) :=
      trivialActionUnderlyingMap F D.ambient D.inclusion.equivariant
    ∀ (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
        sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
          (show F.val ⟶ X.val from (Triv[(splitTorusOver Pt[k] (ULift.{u} (Fin 1))), F]).restrict ▸ A.restrict ▸
            (yonedaGrp.obj (splitTorusOver Pt[k] (ULift.{u} (Fin 1)))).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
      (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z)),
      (coherentFixedConormalDifferential A α i e vertical D.inclusion.closed hF hX
        (groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF)
        (groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase X) hX)
        (groupSchemeActionTriple_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF)).IsMoving 1 := by
  intro F X hF hX A α i e vertical
  letI := (torusReparametrizations_isFiltered D.torus.property).1
  refine (EquivariantConormalDifferentialData.isMoving_iff 1 _).mpr ?_
  refine coherentFixedConormal_moving_of_fixedCharts A α i e vertical D.inclusion.closed hF hX
    D.space.isDM.2.1
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF)
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase X) hX)
    (groupSchemeActionTriple_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF)
    ?_
  intro c hc _ T x hx _hr
  obtain ⟨y, ⟨ept⟩, n, hn⟩ := exists_loop_of_chart_cell D.space.stack A c.target T x hx
  have hH : IsSplitTorusOver Tor(k, 1) :=
    ⟨ULift.{u} (Fin 1), inferInstance, ⟨Iso.refl _⟩⟩
  have h1 := splitTorus_essImage_of_loop hH D.space.stack D.space.isDM.1
    (fun U a b h P => isSeparatedHom_isomToBase_of_isSeparatedStack _
      D.space.isDM.2.1 U a b h P)
    A T y n hn
  have h1' : (HomotopyFixedFiber.evaluateToFiber (𝟙 (yonedaGrp.obj Tor(k, 1)))
      (D.space.action.restrictGroup (yonedaGrp.map D.isogeny) |>.restrictGroup
        (yonedaGrp.map (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom)) T).essImage y := h1
  rw [bigJFixed_fixed_image, bigJFixed_fixed_image] at h1'
  let i₀ : TorusReparametrizations D.torus.val := TorusReparametrizations.ofIsogeny D.isogeny
    ⟨ULift.{u} (Fin 1), inferInstance,
      ⟨(splitTorusOverSpecIso k (ULift.{u} (Fin 1))).symm⟩⟩ D.isIsogeny
  have hsrc : i₀.source = TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)) :=
    TorusReparametrizations.source_ofIsogeny _ _ _
  have hρ : HEq (i₀.presheafIso.inv ≫ i₀.overTarget) (yonedaGrp.map D.isogeny) :=
    (heq_of_eq (TorusReparametrizations.ofIsogeny_presheafIso_inv_overTarget
      D.isogeny _ D.isIsogeny)).trans (cast_heq _ _)
  have transport : ∀ {H₀ H : Grp (Over (Spec (CommRingCat.of k)))} (_ : H₀ = H)
      (φ₀ : yonedaGrp.obj H₀ ⟶ yonedaGrp.obj D.torus.val)
      (φ : yonedaGrp.obj H ⟶ yonedaGrp.obj D.torus.val) (_ : HEq φ₀ φ),
      ∃ τ : yonedaGrp.obj H₀ ⟶ yonedaGrp.obj H, τ ≫ φ = φ₀ := by
    intro H₀ H hH φ₀ φ hφ
    subst hH
    exact ⟨𝟙 _, (Category.id_comp _).trans (eq_of_heq hφ).symm⟩
  obtain ⟨τ, hτ⟩ := transport hsrc _ _ hρ
  let j := splitTorusOverSpecIso k (ULift.{u} (Fin 1))
  have hj : yonedaGrp.map j.inv ≫ yonedaGrp.map j.hom = 𝟙 _ := by
    rw [← yonedaGrp.map_comp, j.inv_hom_id, yonedaGrp.map_id]
  have h2 := HomotopyFixedFiber.essImage_restrict _
    (i₀.presheafIso.hom ≫ τ ≫ yonedaGrp.map j.inv) i₀.overTarget (by
      change (i₀.presheafIso.hom ≫ τ ≫ yonedaGrp.map j.inv) ≫
        (𝟙 _ ≫ yonedaGrp.map j.hom) ≫ yonedaGrp.map D.isogeny = i₀.overTarget
      rw [Category.id_comp, Category.assoc, Category.assoc, ← Category.assoc (yonedaGrp.map j.inv),
        hj, Category.id_comp, hτ, Iso.hom_inv_id_assoc]) D.space.action T y h1'
  have key : ∀ (i₀ : TorusReparametrizations D.torus.val)
      (y : D.space.stack.val.obj ⟨op T⟩),
      (HomotopyFixedFiber.evaluateToFiber i₀.overTarget D.space.action T).essImage y →
      ∃ z : D.fixedPresentation.stackOver.X.toSchPseudofunctor.obj ⟨op T.left⟩,
        Nonempty ((D.fixedPresentation.toOriginalOver.left.app ⟨op T.left⟩).toFunctor.obj z ≅
          SliceExtension.mk (F := D.space.stack.val) T.hom y) := by
    intro i₀ y hy
    rw [← D.fixedPresentation.stages.forget_essImage i₀ T] at hy
    obtain ⟨yStage, ⟨eStage⟩⟩ := hy
    let yCol := ((D.fixedPresentation.colimit.cocone.leg i₀).hom.app
      ⟨op T⟩).toFunctor.obj yStage
    let z : D.fixedPresentation.stackOver.X.toSchPseudofunctor.obj ⟨op T.left⟩ :=
      SliceExtension.mk (F := D.fixedPresentation.colimit.stackification.stack.val) T.hom yCol
    refine ⟨z, ?_⟩
    obtain ⟨isoEv⟩ := D.fixedPresentation.toOriginalOver_iso
    obtain ⟨eEv, heEv⟩ := Stack.StackOver.ofSliceMap_comparison
      D.fixedPresentation.colimit.stackification.stack.property.1
      D.space.stack.property.1
      D.fixedPresentation.colimit.stackification.stack.property.2
      D.space.stack.property.2
      D.fixedPresentation.toOriginal.hom
    have isoEvPt : ((D.fixedPresentation.toOriginalOver.left.app ⟨op T.left⟩).toFunctor.obj z) ≅
        (inclFibre (F := D.space.stack.val) T.left T.hom).obj
          ((D.fixedPresentation.toOriginal.hom.app
            ⟨op T⟩).toFunctor.obj yCol) := by
      refine ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp isoEv
        ⟨op T.left⟩)).app _).symm ≪≫ ?_
      exact (Stack.nonempty_inclFibre_iso_of_comparison _ _ _ _
        D.fixedPresentation.toOriginal.hom
        (Stack.StackOver.ofSliceMap _ _ _ _
          D.fixedPresentation.toOriginal.hom) eEv heEv T.left T.hom yCol).some
    obtain ⟨ecomp, _⟩ := D.fixedPresentation.compatible
    let isoMap := (stackUnderlying (Scheme.fppfTopology.over
      (Spec (CommRingCat.of k)))).toPrelaxFunctor.map₂Iso (ecomp i₀)
    have isoForget0 : ((D.fixedPresentation.stages.forget.leg
          i₀).hom.app ⟨op T⟩).toFunctor.obj yStage ≅
        (D.fixedPresentation.toOriginal.hom.app
          ⟨op T⟩).toFunctor.obj
          (((D.fixedPresentation.colimit.cocone.leg i₀).hom.app
            ⟨op T⟩).toFunctor.obj yStage) :=
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp isoMap
        ⟨op T⟩)).app yStage).symm
    exact ⟨isoEvPt ≪≫
      (inclFibre (F := D.space.stack.val) T.left T.hom).mapIso (isoForget0.symm ≪≫ eStage)⟩
  obtain ⟨z, ⟨a⟩⟩ := key i₀ y h2
  haveI : ((D.inclusion.comparison.left.app ⟨op T.left⟩).toFunctor).IsEquivalence :=
    D.inclusion.isEquivalence (op T.left)
  obtain ⟨yF, ⟨ecomp⟩⟩ :=
    Functor.EssSurj.mem_essImage (F := (D.inclusion.comparison.left.app ⟨op T.left⟩).toFunctor) z
  have eov : (i.left.app ⟨op T.left⟩).toFunctor.obj yF ≅
      (D.fixedPresentation.toOriginalOver.left.app ⟨op T.left⟩).toFunctor.obj
        ((D.inclusion.comparison.left.app ⟨op T.left⟩).toFunctor.obj yF) :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp D.inclusion.overEvaluation
      ⟨op T.left⟩)).app yF
  exact hc.exists_schemeMap_factor x.left yF
    (eov ≪≫ (D.fixedPresentation.toOriginalOver.left.app ⟨op T.left⟩).toFunctor.mapIso ecomp ≪≫
      a ≪≫ ept.symm)

end HodgeAtoms
