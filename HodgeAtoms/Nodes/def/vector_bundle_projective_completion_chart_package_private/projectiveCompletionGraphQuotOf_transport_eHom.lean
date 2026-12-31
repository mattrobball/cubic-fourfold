module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Geometry.RingedSpace.PresheafedSpace
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.finiteLocallyFree_trivialPullbackIso.api
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import TauCeti.AlgebraicGeometry.Modules.Sections
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_carrier_projection_naturality
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.pullbackTrivialObjIso_eq_unitIso

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A top-section equality gives the corresponding equality of maps from the trivial line,
after the canonical pullback and finite locally free comparisons. -/
@[blueprint "HodgeAtoms.Stack.projectiveCompletionGraphSection_eHom_transport_of_topSection_eq"]
theorem projectiveCompletionGraphSection_eHom_transport_of_topSection_eq
    {S : Scheme.{u}} {X : StackOver S} (E : StackFiniteLocallyFreeModule X.X)
    {x' x : X.X.toSchPseudofunctor.CoGrothendieck} (f : x' ⟶ x)
    (eHom' : (InvertibleSheaf.toFiniteLocallyFree x'.base).obj
      (InvertibleSheaf.trivial x'.base) ⟶ E.pullback x')
    (eHom : (InvertibleSheaf.toFiniteLocallyFree x.base).obj
      (InvertibleSheaf.trivial x.base) ⟶ E.pullback x)
    (sTop' : Γ((E.pullback x').obj, ⊤)) (sTop : Γ((E.pullback x).obj, ⊤))
    (heHom' : eHom'.hom = (InvertibleSheaf.trivialObjIsoUnit x'.base).hom ≫
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x').obj).symm sTop')
    (heHom : eHom.hom = (InvertibleSheaf.trivialObjIsoUnit x.base).hom ≫
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x).obj).symm sTop)
    (hsTop : (stackFiniteLocallyFree_trans E f).hom.hom.val.app (op ⊤)
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (E.pullback x)).symm).val.app
        (op ⊤)) (f.base.pullbackSections (E.pullback x).obj ⊤ sTop)) = sTop') :
    eHom' = (finiteLocallyFree_trivialPullbackIso f.base).inv ≫
      (FiniteLocallyFreeSheaf.pullback f.base).map eHom ≫
      (stackFiniteLocallyFree_trans E f).hom := by
  have hmorph : (Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
        (Scheme.Modules.pullback f.base).map
          ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x).obj).symm sTop) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (E.pullback x)).symm ≫
        (stackFiniteLocallyFree_trans E f).hom.hom =
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x').obj).symm sTop' := by
    have hpullMorph : (Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
          (Scheme.Modules.pullback f.base).map
            ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x).obj).symm sTop) =
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback f.base).obj (E.pullback x).obj)).symm
          (f.base.pullbackSections (E.pullback x).obj ⊤ sTop) :=
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_symm_pullbackSections
        f.base (E.pullback x).obj sTop).symm
    apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x').obj).injective
    have e₁ := AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_comp
      (f := (((Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
          (Scheme.Modules.pullback f.base).map
            ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x).obj).symm sTop)) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (E.pullback x)).symm))
      (p := (stackFiniteLocallyFree_trans E f).hom.hom)
    have e₂ := AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_comp
      (f := ((Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
          (Scheme.Modules.pullback f.base).map
            ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x).obj).symm sTop)))
      (p := eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (E.pullback x)).symm)
    rw [← Category.assoc, ← Category.assoc]
    refine e₁.trans ?_
    refine (congrArg (fun z => (stackFiniteLocallyFree_trans E f).hom.hom.val.app (op ⊤) z) e₂).trans ?_
    refine (congrArg (fun z => (stackFiniteLocallyFree_trans E f).hom.hom.val.app (op ⊤)
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (E.pullback x)).symm).val.app (op ⊤)
        ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback f.base).obj (E.pullback x).obj)) z))) hpullMorph).trans ?_
    have hsymm : (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback f.base).obj (E.pullback x).obj))
        ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback f.base).obj (E.pullback x).obj)).symm
          (f.base.pullbackSections (E.pullback x).obj ⊤ sTop)) =
        f.base.pullbackSections (E.pullback x).obj ⊤ sTop := Equiv.apply_symm_apply _ _
    rw [Equiv.apply_symm_apply]
    refine (congrArg (fun z => (stackFiniteLocallyFree_trans E f).hom.hom.val.app (op ⊤)
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (E.pullback x)).symm).val.app (op ⊤) z))
        hsymm).trans ?_
    have htransApp := hsTop
    exact htransApp
  apply ObjectProperty.hom_ext
  let i := InvertibleSheaf.trivialObjIsoUnit x.base
  let j := InvertibleSheaf.trivialObjIsoUnit x'.base
  let F := Scheme.Modules.pullback f.base
  let w := (Scheme.Modules.pullbackObjUnitIso f.base).inv
  let a := (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x).obj).symm sTop
  apply (cancel_epi j.inv).mp
  simp only [ObjectProperty.FullSubcategory.comp_hom, heHom', heHom,
    FiniteLocallyFreeSheaf.pullback_map_hom,
    finiteLocallyFree_trivialPullbackIso_inv_hom, pullbackTrivialObjIso_eq_unitIso,
    Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Category.assoc,
    Iso.inv_hom_id_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    ← Functor.map_comp_assoc]
  have hc1 : j.inv ≫ j.hom ≫
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x').obj).symm sTop' =
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (E.pullback x').obj).symm sTop' :=
    Iso.inv_hom_id_assoc _ _
  have hc2 : i.inv ≫ i.hom ≫ a = a := Iso.inv_hom_id_assoc _ _
  have hcomp := congrArg (fun t => w ≫ F.map t ≫
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (E.pullback x)).symm ≫
    (stackFiniteLocallyFree_trans E f).hom.hom) hc2
  exact (congrArg (fun t => j.inv ≫ j.hom ≫ t) hmorph.symm).trans
    (congrArg (fun t => j.inv ≫ j.hom ≫ t) hcomp.symm)

end HodgeAtoms.Stack
