module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section

public noncomputable section

open CategoryTheory CategoryTheory.Limits Bicategory AlgebraicGeometry Opposite
open TauCeti TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

/-- Given a marked cotangent presentation `p`, a projection `π0`, and a natural family of
projection comparison isomorphisms `projIso`, any two lifts of a fibre object `η` with an
isomorphism `α` to `π0 u` determine the same scheme-level section of the curve of `η`. -/
theorem markedCotangent_lift_unique
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM)
    (π0 : letI := degreeStableMapProperty_isClosed Y n β
      p.U.toSchPseudofunctor ⟶
        sliceExtension (degreeStableMapProperty Y n β).fullsubcategory)
    (projIso : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      ∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
        @Iso ((sliceExtension M₀).obj ⟨op T.left⟩) _
          ((π0.app ⟨op T.left⟩).toFunctor.obj
            (ULiftHom.objDown.{1,1} ((p.eU.app ⟨op T.left⟩).toFunctor.obj
              ((inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom).obj x))))
          ((inclFibre (F := M₀) T.left T.hom).obj (ULiftHom.objDown.{1,1} x.fst)))
    (hnat : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      ∀ (T : Over (Spec (.of ℂ)))
        {x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩} (ψ : x ⟶ y),
          (π0.app ⟨op T.left⟩).toFunctor.map
            ((p.eU.app ⟨op T.left⟩).toFunctor.map
              ((inclFibre (F := (tautologicalCurve Y n β).1) T.left T.hom).map ψ)).down ≫
            (projIso T y).hom =
            (projIso T x).hom ≫
              (inclFibre (F := M₀) T.left T.hom).map ψ.fst.down)
    (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
    (η : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩)
    (u : p.U.toSchPseudofunctor.obj ⟨op T⟩)
    (α : letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      (inclFibre (F := M₀) T g).obj η ≅
        (π0.app ⟨op T⟩).toFunctor.obj u)
    (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
    (eu : (p.eU.app ⟨op T⟩).toFunctor.obj
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) ≅ ULiftHom.objUp.{1,1} u)
    (φ : letI := degreeStableMapProperty_isClosed Y n β
      @Iso ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) _
        (ULiftHom.objDown.{1,1} x.fst) η)
    (hcomm : letI := degreeStableMapProperty_isClosed Y n β
      (π0.app ⟨op T⟩).toFunctor.map eu.hom.down ≫ α.inv =
        (projIso (Over.mk g) x).hom ≫
          (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) T g).map φ.hom)
    (x₀ : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
    (eu₀ : (p.eU.app ⟨op T⟩).toFunctor.obj
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x₀) ≅ ULiftHom.objUp.{1,1} u)
    (φ₀ : letI := degreeStableMapProperty_isClosed Y n β
      @Iso ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) _
        (ULiftHom.objDown.{1,1} x₀.fst) η)
    (hcomm₀ : letI := degreeStableMapProperty_isClosed Y n β
      (π0.app ⟨op T⟩).toFunctor.map eu₀.hom.down ≫ α.inv =
        (projIso (Over.mk g) x₀).hom ≫
          (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) T g).map φ₀.hom) :
    letI := degreeStableMapProperty_isClosed Y n β
    yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
        φ.hom.hom.iso.hom.hom.curve.hom =
      yoneda.preimage (x₀.snd.val.section_.hom ≫ x₀.iso.inv.hom.iso.hom.1.left.hom) ≫
        φ₀.hom.hom.iso.hom.hom.curve.hom := by
  letI := degreeStableMapProperty_isClosed Y n β
  let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
  haveI : (p.eU.app ⟨op T⟩).toFunctor.IsEquivalence := p.eU_isEquivalence T
  haveI : (inclFibre (F := (tautologicalCurve Y n β).1) T g).Full := inclFibre_full T g
  haveI : (inclFibre (F := (tautologicalCurve Y n β).1) T g).Faithful := inclFibre_faithful T g
  haveI : (inclFibre (F := M₀) T g).Full := inclFibre_full T g
  haveI : (inclFibre (F := M₀) T g).Faithful := inclFibre_faithful T g
  let e1 : (p.eU.app ⟨op T⟩).toFunctor.obj
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x₀) ≅
      (p.eU.app ⟨op T⟩).toFunctor.obj
        ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) := eu₀ ≪≫ eu.symm
  let ψ1 : (inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x₀ ⟶
      (inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x :=
    (p.eU.app ⟨op T⟩).toFunctor.preimage e1.hom
  let ψ : x₀ ⟶ x := (inclFibre (F := (tautologicalCurve Y n β).1) T g).preimage ψ1
  have hψ_eU : (p.eU.app ⟨op T⟩).toFunctor.map
      ((inclFibre (F := (tautologicalCurve Y n β).1) T g).map ψ) = e1.hom := by
    rw [Functor.map_preimage, Functor.map_preimage]
  have hnatψ := hnat (Over.mk g) ψ
  have hfst : ψ.fst.down ≫ φ.hom = φ₀.hom := by
    apply (inclFibre (F := M₀) T g).map_injective
    rw [Functor.map_comp]
    apply (cancel_epi (projIso (Over.mk g) x₀).hom).mp
    erw [← Category.assoc, ← hnatψ, Category.assoc, ← hcomm, hψ_eU]
    change (π0.app ⟨op T⟩).toFunctor.map (eu₀.hom.down ≫ eu.inv.down) ≫
      (π0.app ⟨op T⟩).toFunctor.map eu.hom.down ≫ α.inv = _
    rw [Functor.map_comp]
    rw [Category.assoc]
    rw [← Category.assoc ((π0.app ⟨op T⟩).toFunctor.map eu.inv.down)
      ((π0.app ⟨op T⟩).toFunctor.map eu.hom.down) α.inv]
    have hinv : eu.inv.down ≫ eu.hom.down = 𝟙 _ := congrArg ULift.down eu.inv_hom_id
    rw [← Functor.map_comp, hinv, CategoryTheory.Functor.map_id, Category.id_comp, hcomm₀]
  have hcurve : ψ.fst.down.hom.iso.hom.hom.curve.hom ≫
      φ.hom.hom.iso.hom.hom.curve.hom =
      φ₀.hom.hom.iso.hom.hom.curve.hom := by
    rw [← hfst]; rfl
  have hsec := (tautologicalCurve_section_spec Y n β).2.1 (Over.mk g) x₀ x ψ
  have hsec' : yoneda.preimage (x₀.snd.val.section_.hom ≫
        x₀.iso.inv.hom.iso.hom.1.left.hom) ≫
        ψ.fst.down.hom.iso.hom.hom.curve.hom =
      yoneda.preimage (x.snd.val.section_.hom ≫
        x.iso.inv.hom.iso.hom.1.left.hom) := hsec
  rw [← hsec', Category.assoc, hcurve]

end HodgeAtoms.Stack
