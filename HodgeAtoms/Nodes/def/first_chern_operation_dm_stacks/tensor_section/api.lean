module

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_section
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsors.PicardGroupOfARingedSite
import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsors.TensorPowerOfATensorProduct
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorSectionsSite
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalLocalizedSections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeTrivialisationSections
import StacksFrontier.AlgebraicGeometry.DeRham.LineBundle.LaurentChartForms
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PresentationOfSections
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear.api.app_tmul

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The product of two represented rational sections is represented by their tensor. -/
theorem tensorRationalSection_mk {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (A B : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))
    (r : rationalSectionRepresentative X
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj A))
    (s : rationalSectionRepresentative X
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj B)) :
    tensorRationalSection hX A B (rationalSection.mk r) (rationalSection.mk s) =
      rationalSection.mk (tensorRepresentative hX A B r s) := by
  simp [tensorRationalSection]

/-- The dense open of the tensor representative is the intersection of the domains. -/
theorem tensorRepresentative_denseOpen {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (A B : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))
    (r : rationalSectionRepresentative X
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj A))
    (s : rationalSectionRepresentative X
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj B)) :
    (tensorRepresentative hX A B r s).denseOpen.val =
      r.denseOpen.val ∩ s.denseOpen.val := by
  rfl

/-- A tensor representative evaluates to the tensor of the two component values. -/
theorem tensorRepresentative_sectionData_val_apply
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (A B : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))
    (r : rationalSectionRepresentative X
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj A))
    (s : rationalSectionRepresentative X
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).obj B))
    (E : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (hr : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ E.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) E.v) t ∈
          r.denseOpen.val)
    (hs : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ E.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) E.v) t ∈
          s.denseOpen.val)
    (ht : ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ E.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom g.hom) E.v) t ∈
          (tensorRepresentative hX A B r s).denseOpen.val) :
    (tensorRepresentative hX A B r s).sectionData.val (op ⟨E, ht⟩) =
      tensorSectionValue (structureSheafCommRing X.toSchPseudofunctor) A B (op E)
        (r.sectionData.val (op ⟨E, hr⟩)) (s.sectionData.val (op ⟨E, hs⟩)) := by
  rfl

/-- The tensor-section comparison is the sheafification of the pure tensor. -/
theorem tensorSectionValue_eq_sheafification
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (M N : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R))
    (U : Cᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    tensorSectionValue R M N U m n =
      (TauCeti.SheafOfModules.tensorProductIso R M N).inv.val.app U
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
            (M.val ⊗ N.val)).app U (TensorProduct.tmul _ m n)) := by
  unfold tensorSectionValue
  rw [CategoryTheory.Sheaf.moduleTensorBilinearSheafMap_app_tmul]
  let z := (((PresheafOfModules.sheafificationAdjunction
    (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
      (M.val ⊗ N.val)).app U (TensorProduct.tmul _ m n))
  have hcancel : (SheafOfModules.tensorUnderlyingIso M N).hom.val.app U
      ((SheafOfModules.tensorUnderlyingIso M N).inv.val.app U z) = z := by
    have h := congrArg (fun f => (f.val.app U).hom z)
      (Iso.inv_hom_id (SheafOfModules.tensorUnderlyingIso M N))
    exact h
  change (TauCeti.SheafOfModules.tensorProductIso R M N).inv.val.app U
      ((SheafOfModules.tensorUnderlyingIso M N).hom.val.app U
        ((SheafOfModules.tensorUnderlyingIso M N).inv.val.app U z)) =
    (TauCeti.SheafOfModules.tensorProductIso R M N).inv.val.app U z
  exact congrArg ((TauCeti.SheafOfModules.tensorProductIso R M N).inv.val.app U) hcancel

/-- Tensoring scalar multiples multiplies their coefficients. -/
theorem tensorSectionValue_smul_smul
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (M N : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R))
    (U : Cᵒᵖ) (r s : R.obj.obj U) (m : M.val.obj U) (n : N.val.obj U) :
    tensorSectionValue R M N U (r • m) (s • n) =
      (r * s) • tensorSectionValue R M N U m n := by
  rw [tensorSectionValue_eq_sheafification R M N U (r • m) (s • n),
    tensorSectionValue_eq_sheafification R M N U m n,
    TensorProduct.smul_tmul_smul]
  let e := TauCeti.SheafOfModules.tensorProductIso R M N
  let f := ((PresheafOfModules.sheafificationAdjunction
    (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app (M.val ⊗ N.val)).app U
  let z := TensorProduct.tmul (R.obj.obj U) m n
  change e.inv.val.app U (f ((r * s) • z)) = (r * s) • e.inv.val.app U (f z)
  have hf := f.hom.map_smul (r * s) z
  have he := (e.inv.val.app U).hom.map_smul (r * s) (f z)
  exact (congrArg (e.inv.val.app U) hf).trans he

/-- The tensor of two local generators is a local generator. -/
theorem tensorSectionValue_generator_bijective
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (M N : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R))
    (U : C) (m : M.val.obj (op U)) (n : N.val.obj (op U))
    (hm : ∀ (V : C) (f : V ⟶ U), Function.Bijective
      (fun r : R.obj.obj (op V) => r • M.val.restrictₛₗ f.op m))
    (hn : ∀ (V : C) (f : V ⟶ U), Function.Bijective
      (fun r : R.obj.obj (op V) => r • N.val.restrictₛₗ f.op n)) :
    Function.Bijective (fun r : R.obj.obj (op U) =>
      r • tensorSectionValue R M N (op U) m n) := by
  let site : Stacks.AlgebraicGeometry.RingedSite.{u, u, u} := { C := C, J := J, O := R }
  let hR : Presheaf.IsSheaf J
      (Stacks.SheafOfModules.TensorSheafification.structureRingPresheaf R.obj) :=
    (TauCeti.SheafOfModules.ringCatSheaf R).property
  let e := TauCeti.SheafOfModules.tensorProductIso R M N
  let j := Stacks.SheafOfModules.sheafifyIsoSheafTensor R.obj hR M N
  let i := e ≪≫ j
  let z := (((PresheafOfModules.sheafificationAdjunction
    (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
      (M.val ⊗ N.val)).app (op U) (TensorProduct.tmul _ m n))
  have hcancel : e.hom.val.app (op U) (e.inv.val.app (op U) z) = z := by
    have h := congrArg (fun f => (f.val.app (op U)).hom z) (Iso.inv_hom_id e)
    exact h
  have hcomp := Stacks.PullbackTensorSectionsSite.sheafifyIsoSheafTensor_hom_shSec
    R.obj hR M N (op U) (TensorProduct.tmul _ m n)
  have hmap : i.hom.val.app (op U) (tensorSectionValue R M N (op U) m n) =
      Stacks.Cohomology.Torsors.Generators.tensorSection site M N U m n := by
    rw [tensorSectionValue_eq_sheafification R M N (op U) m n]
    change j.hom.val.app (op U) (e.hom.val.app (op U) (e.inv.val.app (op U) z)) = _
    rw [hcancel, Stacks.Cohomology.Torsors.Generators.tensorSection_eq site M N U m n,
      Stacks.SheafOfModules.tensorSectionsAt_eq R.obj hR (op U) M N m n]
    exact hcomp
  have hgen := Stacks.Cohomology.Torsors.Generators.tensorSection_bijective
    site M N U m n hm hn
  letI : IsIso i.hom := Iso.isIso_hom i
  have hi := Stacks.SheafOfModules.bijective_val_app_of_isIso i.hom (op U)
  apply (Function.Bijective.of_comp_iff' hi _).1
  have hfun : (fun r : R.obj.obj (op U) =>
      i.hom.val.app (op U) (r • tensorSectionValue R M N (op U) m n)) =
      (fun r => r • Stacks.Cohomology.Torsors.Generators.tensorSection site M N U m n) := by
    funext r
    exact ((i.hom.val.app (op U)).hom.map_smul r _).trans (congrArg (r • ·) hmap)
  change Function.Bijective (fun r : R.obj.obj (op U) =>
    i.hom.val.app (op U) (r • tensorSectionValue R M N (op U) m n))
  rw [hfun]
  exact hgen

/-- Two generating local sections induce a frame of their tensor product. -/
theorem tensorSectionValue_frame_of_generators
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (M N : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R))
    (U : C) (m : M.val.obj (op U)) (n : N.val.obj (op U))
    (hm : ∀ (V : C) (f : V ⟶ U), Function.Bijective
      (fun r : R.obj.obj (op V) => r • M.val.restrictₛₗ f.op m))
    (hn : ∀ (V : C) (f : V ⟶ U), Function.Bijective
      (fun r : R.obj.obj (op V) => r • N.val.restrictₛₗ f.op n)) :
    ∃ e : SheafOfModules.unit ((TauCeti.SheafOfModules.ringCatSheaf R).over U) ≅
        (TauCeti.SheafOfModules.tensorProduct R M N).over U,
      e.hom.val.app (op (Over.mk (𝟙 U)))
          (1 : ((TauCeti.SheafOfModules.ringCatSheaf R).over U).obj.obj
            (op (Over.mk (𝟙 U)))) = tensorSectionValue R M N (op U) m n := by
  let P := TauCeti.SheafOfModules.tensorProduct R M N
  let p := tensorSectionValue R M N (op U) m n
  have hp : ∀ (V : C) (f : V ⟶ U), Function.Bijective
      (fun r : R.obj.obj (op V) => r • P.val.map f.op p) := by
    intro V f
    have hmV : ∀ (Z : C) (g : Z ⟶ V), Function.Bijective
        (fun r : R.obj.obj (op Z) => r • M.val.restrictₛₗ g.op (M.val.map f.op m)) := by
      intro Z g
      have h := hm Z (g ≫ f)
      change Function.Bijective (fun r : R.obj.obj (op Z) =>
        r • M.val.map g.op (M.val.map f.op m))
      rw [← PresheafOfModules.map_comp_apply, ← op_comp]
      exact h
    have hnV : ∀ (Z : C) (g : Z ⟶ V), Function.Bijective
        (fun r : R.obj.obj (op Z) => r • N.val.restrictₛₗ g.op (N.val.map f.op n)) := by
      intro Z g
      have h := hn Z (g ≫ f)
      change Function.Bijective (fun r : R.obj.obj (op Z) =>
        r • N.val.map g.op (N.val.map f.op n))
      rw [← PresheafOfModules.map_comp_apply, ← op_comp]
      exact h
    change Function.Bijective (fun r : R.obj.obj (op V) =>
      r • (TauCeti.SheafOfModules.tensorProduct R M N).val.map f.op
        (tensorSectionValue R M N (op U) m n))
    rw [tensorSectionValue_natural R M N f.op m n]
    exact tensorSectionValue_generator_bijective R M N V (M.val.map f.op m)
      (N.val.map f.op n) hmV hnV
  refine ⟨(Stacks.SheafOfModules.overIsoUnitOfBijectiveSmul P U p hp).symm, ?_⟩
  exact Stacks.SheafOfModules.generator_overIsoUnitOfBijectiveSmul P U p hp

/-- The basis section of a slice frame remains a generator on every object over the slice. -/
theorem frame_generator_bijective
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) (M : SheafOfModules R) (U : C)
    (e : SheafOfModules.unit (R.over U) ≅ M.over U) :
    let m := e.hom.val.app (op (Over.mk (𝟙 U)))
      (1 : (R.over U).obj.obj (op (Over.mk (𝟙 U))))
    ∀ (V : C) (f : V ⟶ U), Function.Bijective
      (fun r : R.obj.obj (op V) => r • M.val.map f.op m) := by
  intro m V f
  let k : Over.mk f ⟶ Over.mk (𝟙 U) := Over.homMk f (by simp)
  letI : IsIso e.hom := Iso.isIso_hom e
  have hbij := Stacks.SheafOfModules.bijective_val_app_of_isIso e.hom (op (Over.mk f))
  have hfun : (fun r : R.obj.obj (op V) => e.hom.val.app (op (Over.mk f)) r) =
      (fun r => r • M.val.map f.op m) := by
    funext r
    exact Stacks.SheafOfModules.unit_hom_app_eq_smul (R.over U) e.hom k r
  rw [← hfun]
  exact hbij

/-- The tensor-product frame has the tensor of the original frame sections as generator. -/
theorem tensorSectionValue_frame_of_frames
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (M N : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R))
    (U : C)
    (eM : SheafOfModules.unit ((TauCeti.SheafOfModules.ringCatSheaf R).over U) ≅ M.over U)
    (eN : SheafOfModules.unit ((TauCeti.SheafOfModules.ringCatSheaf R).over U) ≅ N.over U) :
    ∃ e : SheafOfModules.unit ((TauCeti.SheafOfModules.ringCatSheaf R).over U) ≅
        (TauCeti.SheafOfModules.tensorProduct R M N).over U,
      ∀ (V : C) (f : V ⟶ U),
        e.hom.val.app (op (Over.mk f)) (1 : R.obj.obj (op V)) =
          tensorSectionValue R M N (op V)
            (eM.hom.val.app (op (Over.mk f)) (1 : R.obj.obj (op V)))
            (eN.hom.val.app (op (Over.mk f)) (1 : R.obj.obj (op V))) := by
  let S := TauCeti.SheafOfModules.ringCatSheaf R
  let P := TauCeti.SheafOfModules.tensorProduct R M N
  let m : M.val.obj (op U) := eM.hom.val.app (op (Over.mk (𝟙 U))) (1 : R.obj.obj (op U))
  let n : N.val.obj (op U) := eN.hom.val.app (op (Over.mk (𝟙 U))) (1 : R.obj.obj (op U))
  have hm := frame_generator_bijective S M U eM
  have hn := frame_generator_bijective S N U eN
  obtain ⟨e, he⟩ := tensorSectionValue_frame_of_generators R M N U m n hm hn
  refine ⟨e, ?_⟩
  intro V f
  let k : Over.mk f ⟶ Over.mk (𝟙 U) := Over.homMk f (by simp)
  have hM : eM.hom.val.app (op (Over.mk f)) (1 : R.obj.obj (op V)) =
      M.val.map f.op m := by
    have h := Stacks.SheafOfModules.unit_hom_app_eq_smul (S.over U) eM.hom k
      (1 : R.obj.obj (op V))
    change eM.hom.val.app (op (Over.mk f)) (1 : R.obj.obj (op V)) =
      (1 : R.obj.obj (op V)) • M.val.map f.op m at h
    simpa only [one_smul] using h
  have hN : eN.hom.val.app (op (Over.mk f)) (1 : R.obj.obj (op V)) =
      N.val.map f.op n := by
    have h := Stacks.SheafOfModules.unit_hom_app_eq_smul (S.over U) eN.hom k
      (1 : R.obj.obj (op V))
    change eN.hom.val.app (op (Over.mk f)) (1 : R.obj.obj (op V)) =
      (1 : R.obj.obj (op V)) • N.val.map f.op n at h
    simpa only [one_smul] using h
  have hP : e.hom.val.app (op (Over.mk f)) (1 : R.obj.obj (op V)) =
      P.val.map f.op (tensorSectionValue R M N (op U) m n) := by
    have h := Stacks.SheafOfModules.unit_hom_app_eq_smul (S.over U) e.hom k
      (1 : R.obj.obj (op V))
    change e.hom.val.app (op (Over.mk f)) (1 : R.obj.obj (op V)) =
      (1 : R.obj.obj (op V)) • P.val.map f.op
        (e.hom.val.app (op (Over.mk (𝟙 U))) (1 : R.obj.obj (op U))) at h
    rw [one_smul] at h
    have he' : (show P.val.obj (op U) from
        e.hom.val.app (op (Over.mk (𝟙 U))) (1 : R.obj.obj (op U))) =
        tensorSectionValue R M N (op U) m n := he
    exact h.trans (congrArg ((P.val.map f.op).hom) he')
  rw [hP, hM, hN]
  exact tensorSectionValue_natural R M N f.op m n

end HodgeAtoms.Stack
