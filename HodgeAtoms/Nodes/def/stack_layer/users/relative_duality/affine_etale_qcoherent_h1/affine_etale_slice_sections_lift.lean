module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_epi_single_affine_lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_associated_sheaf_unit_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_qcoh_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_associated_sheaf_cech_h1_vanish

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- On the slice of `X_et` over an affine étale object `U`, global sections lift along an
epimorphism of modules whose kernel is isomorphic to a fixed quasi-coherent module. -/
@[blueprint "def.stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_slice_sections_lift"]
theorem affineEtaleSliceSectionsLift (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X)
    (M : SheafOfModules.{u + 1} (structureSheaf X))
    (A : Scheme.{u}) (hA : IsAffine A)
    (e : U.V ≅ AlgSpace.ofScheme.obj A)
    (hM : (M.over U).IsQuasicoherent)
    {P Q : SheafOfModules.{u + 1} ((structureSheaf X).over U)} (p : P ⟶ Q) [Epi p]
    (hpKer : Nonempty (kernel p ≅ M.over U))
    (s : Q.sections) :
    ∃ t : P.sections, SheafOfModules.sectionsMap p t = s := by
  obtain ⟨V, hVaff, hVcov, tV, htV⟩ := affineEtaleEpiSingleAffineLift X U A hA e p s
  obtain ⟨eKer⟩ := hpKer
  obtain ⟨presM⟩ := affineEtaleQcohPresentation X U A hA e (M.over U) hM
  have hKpres : Nonempty (kernel p).Presentation := ⟨presM.ofIsIso eKer.inv⟩
  have := affineEtaleAssociatedSheafUnitIsIso X U A hA e
  obtain ⟨N, ⟨eAssoc⟩⟩ := exists_associatedSheaf_iso_of_presentation
    ((structureSheaf X).over U) Over.mkIdTerminal hKpres
  refine sections_lift_of_cover_lift_and_cech_vanish Over.mkIdTerminal.{u + 1, u + 1} hVcov p s
    tV htV (fun c hnat hcoc => ?_)
  let L := associatedSheafFunctor ((structureSheaf X).over U) Over.mkIdTerminal
  let c' : ∀ (W : Over U) (_w₁ _w₂ : W ⟶ V), (L.obj N).val.obj (op W) :=
    fun W w₁ w₂ => eAssoc.inv.val.app (op W) (c W w₁ w₂)
  have hnat' : ∀ {W' W : Over U} (g : W' ⟶ W) (w₁ w₂ : W ⟶ V),
      (L.obj N).val.presheaf.map g.op (c' W w₁ w₂) = c' W' (g ≫ w₁) (g ≫ w₂) := by
    intro W' W g w₁ w₂
    have hn : eAssoc.inv.val.app (op W') ((kernel p).val.presheaf.map g.op (c W w₁ w₂)) =
        (L.obj N).val.presheaf.map g.op (eAssoc.inv.val.app (op W) (c W w₁ w₂)) :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (eAssoc.inv.val.naturality g.op))
        (c W w₁ w₂)
    exact hn.symm.trans (congrArg (fun y => eAssoc.inv.val.app (op W') y) (hnat g w₁ w₂))
  have hcoc' : ∀ (W : Over U) (w₁ w₂ w₃ : W ⟶ V), c' W w₁ w₂ + c' W w₂ w₃ = c' W w₁ w₃ := by
    intro W w₁ w₂ w₃
    dsimp [c']
    rw [← map_add, hcoc W w₁ w₂ w₃]
  obtain ⟨kV', hkV'⟩ := affineEtaleAssociatedSheafCechH1Vanish X U A hA e V hVaff hVcov N
    c' hnat' hcoc'
  refine ⟨eAssoc.hom.val.app (op V) kV', fun W w₁ w₂ => ?_⟩
  have hn₁ : eAssoc.hom.val.app (op W) ((L.obj N).val.presheaf.map w₁.op kV') =
      (kernel p).val.presheaf.map w₁.op (eAssoc.hom.val.app (op V) kV') :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (eAssoc.hom.val.naturality w₁.op)) kV'
  have hn₂ : eAssoc.hom.val.app (op W) ((L.obj N).val.presheaf.map w₂.op kV') =
      (kernel p).val.presheaf.map w₂.op (eAssoc.hom.val.app (op V) kV') :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (eAssoc.hom.val.naturality w₂.op)) kV'
  have hinv : eAssoc.hom.val.app (op W) (eAssoc.inv.val.app (op W) (c W w₁ w₂)) = c W w₁ w₂ :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      (congrArg (fun f : kernel p ⟶ kernel p => f.val.app (op W)) eAssoc.inv_hom_id))
      (c W w₁ w₂)
  have hsub : eAssoc.hom.val.app (op W)
      ((L.obj N).val.presheaf.map w₁.op kV' - (L.obj N).val.presheaf.map w₂.op kV') =
      eAssoc.hom.val.app (op W) ((L.obj N).val.presheaf.map w₁.op kV') -
      eAssoc.hom.val.app (op W) ((L.obj N).val.presheaf.map w₂.op kV') :=
    (eAssoc.hom.val.app (op W)).hom.map_sub _ _
  have h1 : (kernel p).val.presheaf.map w₁.op (eAssoc.hom.val.app (op V) kV') -
      (kernel p).val.presheaf.map w₂.op (eAssoc.hom.val.app (op V) kV') =
      eAssoc.hom.val.app (op W)
        ((L.obj N).val.presheaf.map w₁.op kV' - (L.obj N).val.presheaf.map w₂.op kV') := by
    rw [hn₁.symm, hn₂.symm]
    exact hsub.symm
  have h2 : eAssoc.hom.val.app (op W)
      ((L.obj N).val.presheaf.map w₁.op kV' - (L.obj N).val.presheaf.map w₂.op kV') =
      eAssoc.hom.val.app (op W) (c' W w₁ w₂) :=
    congrArg (fun y => eAssoc.hom.val.app (op W) y) (hkV' W w₁ w₂)
  exact h1.trans (h2.trans hinv)

end HodgeAtoms.Stack
