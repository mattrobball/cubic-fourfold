module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.AlgebraicGeometry.RelativeSpec.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Algebra.Functoriality

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open MonoidalCategory HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Section formula for the adjoint built from a chart map: applying the composite
adjunction transpose to a section of the ideal sheaf over an affine open `W` gives
the pullback along `fU` of the chart map's value. -/
theorem chartMapSectionFormula
    {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (ψ : i.ker.sheaf ⟶ (Scheme.Modules.pushforward
        (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered i.ker)).toBase).obj
      (𝟙_ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).glued.Modules))
    (fU : i.normalCone ⟶ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).glued)
    (hfU : fU ≫ (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).toBase = i.normalConeToBase ≫ i)
    (W : P.affineOpens) (xI : Γ(i.ker.sheaf, W.1)) :
    let δU : (Scheme.Modules.pullback (i.normalConeToBase ≫ i)).obj i.ker.sheaf ⟶
        𝟙_ i.normalCone.Modules :=
      (Scheme.Modules.pullbackCongr hfU).inv.app i.ker.sheaf ≫
        (Scheme.Modules.pullbackComp fU
          (Scheme.AffineZariskiSite.relativeGluingData
            (gradedStructureMap_coequifibered i.ker)).toBase).inv.app i.ker.sheaf ≫
          (Scheme.Modules.pullback fU).map (((Scheme.Modules.pullbackPushforwardAdjunction (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase).homEquiv _ _).symm ψ) ≫
            (Scheme.Modules.pullbackObjUnitIso fU).hom
    let δcompU := (Scheme.Modules.pullbackComp i.normalConeToBase i).hom.app i.ker.sheaf ≫ δU
    let BU := (Scheme.Modules.pullbackPushforwardAdjunction i.normalConeToBase).homEquiv _ _
      δcompU
    let A'U := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ BU
    A'U.app W.1 xI = fU.appLE
      ((Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1)
      (i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1))
      (congrArg (fun h => h ⁻¹ᵁ W.1) hfU).ge
      (ψ.app W.1 xI) := by
  intro δU δcompU BU A'U
  set ψhat := ((Scheme.Modules.pullbackPushforwardAdjunction (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase).homEquiv _ _).symm ψ with hψhat
  have hopenU : fU ⁻¹ᵁ ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) = i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1) :=
    congrArg (fun h => h ⁻¹ᵁ W.1) hfU
  set eopen : (i.normalConeToBase ≫ i) ⁻¹ᵁ W.1 = fU ⁻¹ᵁ ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) :=
    congrArg (fun h => h ⁻¹ᵁ W.1) hfU.symm with heopen
  have h1 : A'U.app W.1 xI = BU.app (i ⁻¹ᵁ W.1)
      (i.pullbackSections i.ker.sheaf W.1 xI) :=
    Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply i BU W.1 xI
  have h2 : BU.app (i ⁻¹ᵁ W.1) (i.pullbackSections i.ker.sheaf W.1 xI) =
      δcompU.app (i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1))
        (i.normalConeToBase.pullbackSections ((Scheme.Modules.pullback i).obj i.ker.sheaf)
          (i ⁻¹ᵁ W.1) (i.pullbackSections i.ker.sheaf W.1 xI)) :=
    Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply i.normalConeToBase
      δcompU (i ⁻¹ᵁ W.1) (i.pullbackSections i.ker.sheaf W.1 xI)
  have h3 : δcompU.app (i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1))
        (i.normalConeToBase.pullbackSections ((Scheme.Modules.pullback i).obj i.ker.sheaf)
          (i ⁻¹ᵁ W.1) (i.pullbackSections i.ker.sheaf W.1 xI)) =
      δU.app (i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1))
        ((i.normalConeToBase ≫ i).pullbackSections i.ker.sheaf W.1 xI) := by
    have hcomp := Scheme.Hom.pullbackSections_comp i i.ker.sheaf W.1 i.normalConeToBase xI
    have hhom : ((Scheme.Modules.pullbackComp i.normalConeToBase i).hom.app i.ker.sheaf).app
          (i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1))
          (i.normalConeToBase.pullbackSections ((Scheme.Modules.pullback i).obj i.ker.sheaf)
            (i ⁻¹ᵁ W.1) (i.pullbackSections i.ker.sheaf W.1 xI)) =
        (i.normalConeToBase ≫ i).pullbackSections i.ker.sheaf W.1 xI := by
      rw [← hcomp]
      have h2 := congrArg (fun a => a.app (i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1))
          ((i.normalConeToBase ≫ i).pullbackSections i.ker.sheaf W.1 xI))
        ((Scheme.Modules.pullbackComp i.normalConeToBase i).app i.ker.sheaf).inv_hom_id
      simp only [Iso.app_hom, Iso.app_inv, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at h2
      exact h2
    show (((Scheme.Modules.pullbackComp i.normalConeToBase i).hom.app i.ker.sheaf ≫ δU).app
        (i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1))
        (i.normalConeToBase.pullbackSections ((Scheme.Modules.pullback i).obj i.ker.sheaf)
          (i ⁻¹ᵁ W.1) (i.pullbackSections i.ker.sheaf W.1 xI))) = _
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hhom]
  have h4 : δU.app (i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1))
        ((i.normalConeToBase ≫ i).pullbackSections i.ker.sheaf W.1 xI) =
      i.normalCone.presheaf.map (eqToHom eopen).op
        (fU.app ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1)
          (ψ.app W.1 xI)) := by
    have hψapp : ψhat.app ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1)
        ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase.pullbackSections i.ker.sheaf W.1 xI) = ψ.app W.1 xI := by
      have hψeq : (Scheme.Modules.pullbackPushforwardAdjunction (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase).homEquiv _ _
          ψhat = ψ := by
        rw [hψhat]
        exact Equiv.apply_symm_apply _ _
      have h := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase
        ψhat W.1 xI
      rw [hψeq] at h
      exact h.symm
    have hβ := Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections fU (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase
      ψhat (Scheme.Modules.pullbackObjUnitIso fU).hom W.1 xI
    rw [hψapp] at hβ
    have hunit : (Scheme.Modules.pullbackObjUnitIso fU).hom.app (fU ⁻¹ᵁ ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase
          ⁻¹ᵁ W.1))
        (fU.pullbackSections (𝟙_ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).glued.Modules) ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1)
          (ψ.app W.1 xI)) =
        fU.app ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) (ψ.app W.1 xI) := by
      have h := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε fU ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase
        ⁻¹ᵁ W.1) (ψ.app W.1 xI)
      simp only [Scheme.Modules.sectionsFunctor_ε] at h
      exact h
    rw [hunit] at hβ
    have hA := Scheme.Modules.pullbackCongr_comp_app_pullbackSections hfU.symm
      (𝟙 i.ker.sheaf) ((Scheme.Modules.pullbackComp fU (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase).inv.app i.ker.sheaf ≫
        (Scheme.Modules.pullback fU).map ψhat ≫
          (Scheme.Modules.pullbackObjUnitIso fU).hom) W.1 xI
    have hδ : δU = (Scheme.Modules.pullbackCongr hfU.symm).hom.app i.ker.sheaf ≫
        (Scheme.Modules.pullback (fU ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase)).map (𝟙 i.ker.sheaf) ≫ ((Scheme.Modules.pullbackComp fU (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase).inv.app i.ker.sheaf ≫
          (Scheme.Modules.pullback fU).map ψhat ≫
            (Scheme.Modules.pullbackObjUnitIso fU).hom) := by
      show (Scheme.Modules.pullbackCongr hfU).inv.app i.ker.sheaf ≫ ((Scheme.Modules.pullbackComp fU (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase).inv.app i.ker.sheaf ≫
          (Scheme.Modules.pullback fU).map ψhat ≫
            (Scheme.Modules.pullbackObjUnitIso fU).hom) = _
      simp [Scheme.Modules.pullbackCongr]
    rw [hδ]
    exact hA.trans (congrArg (i.normalCone.presheaf.map (eqToHom eopen).op) hβ)
  have h5 : fU.appLE ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) (i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1)) hopenU.ge
        (ψ.app W.1 xI) =
      i.normalCone.presheaf.map (eqToHom eopen).op
        (fU.app ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1)
          (ψ.app W.1 xI)) := by
    show i.normalCone.presheaf.map (homOfLE hopenU.ge).op
        (fU.app ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) (ψ.app W.1 xI)) = _
    exact congrArg (fun φ : (i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1)) ⟶
        (fU ⁻¹ᵁ ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1)) => i.normalCone.presheaf.map φ.op
      (fU.app ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) (ψ.app W.1 xI))) (Subsingleton.elim _ _)
  rw [h1, h2, h3, h4, h5]

/-- Pulling a linear functional back along `α` transposes to composing its adjoint
with the pullback of regular functions along `α`. -/
theorem chartMapAdjointPullback
    {U P S : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i] (g : S ⟶ U)
    (α : S ⟶ i.normalCone) (hα : α ≫ i.normalConeToBase = g)
    (BU : (Scheme.Modules.pullback i).obj i.ker.sheaf ⟶
      (Scheme.Modules.pushforward i.normalConeToBase).obj (𝟙_ i.normalCone.Modules))
    (m : (Scheme.Modules.pullback g).obj i.conormal.obj ⟶
      (Scheme.Modules.pullback g).obj (𝟙_ U.Modules))
    (hmapp : m = Pseudofunctor.LocallyDiscreteOpToCat.pullHom
      (F := TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor)
      (f₁ := i.normalConeToBase) (f₂ := i.normalConeToBase)
      (((Scheme.Modules.pullbackPushforwardAdjunction i.normalConeToBase).homEquiv _ _).symm
        (i.conormalObjIsoPullbackKer.hom ≫ BU) ≫
          (Scheme.Modules.pullbackObjUnitIso i.normalConeToBase).inv)
      α g g hα hα) :
    (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
        (i.conormalObjIsoPullbackKer.inv ≫
          (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
            (m ≫ (Scheme.Modules.pullbackObjUnitIso g).hom)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ BU) ≫
        (Scheme.Modules.pushforward i).map
          (Scheme.Hom.pushforwardStructureAlgebraMap α hα).hom.hom := by
  set mU' := i.conormalObjIsoPullbackKer.hom ≫ BU with hmU'
  set mU := ((Scheme.Modules.pullbackPushforwardAdjunction i.normalConeToBase).homEquiv _ _).symm
    mU' ≫ (Scheme.Modules.pullbackObjUnitIso i.normalConeToBase).inv with hmU
  set A'U := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ BU with hA'U
  set m' := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
    (m ≫ (Scheme.Modules.pullbackObjUnitIso g).hom) with hm'
  set m'' := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
    (i.conormalObjIsoPullbackKer.inv ≫ m') with hm''
  erw [← hmU'] at hmapp
  erw [← hmU] at hmapp
  have hcancel : (Scheme.Modules.pullbackComp α i.normalConeToBase).hom.app (𝟙_ U.Modules) ≫
      ((Scheme.Modules.pullbackComp α i.normalConeToBase).inv.app (𝟙_ U.Modules) ≫
        ((Scheme.Modules.pullback α).map (Scheme.Modules.pullbackObjUnitIso
          i.normalConeToBase).hom ≫ (Scheme.Modules.pullbackObjUnitIso α).hom)) =
    ((Scheme.Modules.pullback α).map (Scheme.Modules.pullbackObjUnitIso
      i.normalConeToBase).hom ≫ (Scheme.Modules.pullbackObjUnitIso α).hom) := by
    rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  have htail : (Scheme.Modules.pullback α).map mU ≫
      (Scheme.Modules.pullbackComp α i.normalConeToBase).hom.app (𝟙_ U.Modules) ≫
        (Scheme.Modules.pullbackCongr hα).hom.app (𝟙_ U.Modules) ≫
          (Scheme.Modules.pullbackObjUnitIso g).hom =
      (Scheme.Modules.pullback α).map (mU ≫
        (Scheme.Modules.pullbackObjUnitIso i.normalConeToBase).hom) ≫
          (Scheme.Modules.pullbackObjUnitIso α).hom := by
    rw [Functor.map_comp, Scheme.Modules.pullbackObjUnitIso_congr hα,
      ← Scheme.Modules.pullbackObjUnitIso_comp α i.normalConeToBase, hcancel, hmU]
    simp only [← Category.assoc, ← Functor.map_comp]
  have hmu : m ≫ (Scheme.Modules.pullbackObjUnitIso g).hom =
      (Scheme.Modules.pullbackCongr hα).inv.app i.conormal.obj ≫
        (Scheme.Modules.pullbackComp α i.normalConeToBase).inv.app i.conormal.obj ≫
          (Scheme.Modules.pullback α).map (mU ≫
            (Scheme.Modules.pullbackObjUnitIso i.normalConeToBase).hom) ≫
            (Scheme.Modules.pullbackObjUnitIso α).hom := by
    rw [hmapp, TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_pullHom mU α g g
      hα hα]
    simp only [Category.assoc]
    rw [htail]
  have htrans := AlgebraicGeometry.Scheme.Hom.pullbackPushforwardAdjunction_homEquiv_pullback_map
    α hα i.conormal.obj (mU ≫ (Scheme.Modules.pullbackObjUnitIso i.normalConeToBase).hom)
  have hφ : (Scheme.Modules.pullbackPushforwardAdjunction i.normalConeToBase).homEquiv
      i.conormal.obj (𝟙_ i.normalCone.Modules)
      (mU ≫ (Scheme.Modules.pullbackObjUnitIso i.normalConeToBase).hom) = mU' := by
    simp only [hmU, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact Equiv.apply_symm_apply _ _
  have step1 : (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
      (i.conormalObjIsoPullbackKer.inv ≫ mU' ≫
        (Scheme.Hom.pushforwardStructureAlgebraMap α hα).hom.hom) =
    A'U ≫ (Scheme.Modules.pushforward i).map
      (Scheme.Hom.pushforwardStructureAlgebraMap α hα).hom.hom := by
    have hassoc : i.conormalObjIsoPullbackKer.inv ≫ mU' ≫
        (Scheme.Hom.pushforwardStructureAlgebraMap α hα).hom.hom =
      (i.conormalObjIsoPullbackKer.inv ≫ mU') ≫
        (Scheme.Hom.pushforwardStructureAlgebraMap α hα).hom.hom := rfl
    erw [hassoc, Adjunction.homEquiv_naturality_right (adj :=
      Scheme.Modules.pullbackPushforwardAdjunction i)
      (f := i.conormalObjIsoPullbackKer.inv ≫ mU')
      (g := (Scheme.Hom.pushforwardStructureAlgebraMap α hα).hom.hom)]
    congr 1
    rw [hA'U, hmU']
    have hcancel2 : i.conormalObjIsoPullbackKer.inv ≫ i.conormalObjIsoPullbackKer.hom ≫ BU =
        BU := by
      have hassoc2 : i.conormalObjIsoPullbackKer.inv ≫ i.conormalObjIsoPullbackKer.hom ≫ BU =
          (i.conormalObjIsoPullbackKer.inv ≫ i.conormalObjIsoPullbackKer.hom) ≫ BU := rfl
      erw [hassoc2, Iso.inv_hom_id, Category.id_comp]
    exact congrArg _ hcancel2
  rw [hm'', hm', hmu, htrans, hφ]
  exact step1

/-- The chart computation: on a chart factorization through `W`, the adjoint sends
`x` in the ideal to the restriction of `χ*([x])`. -/
theorem chartMapChartComputation
    {U P S : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (ψ : i.ker.sheaf ⟶ (Scheme.Modules.pushforward (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase).obj
      (𝟙_ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).glued.Modules))
(hψ : ∀ (W : P.affineOpens) (t : Γ(i.ker.sheaf, W.1))
    (h : ((Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).cover.f ⟨W.1, W.2⟩) ⁻¹ᵁ
      ((Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) = ⊤),
    ((Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).cover.X ⟨W.1, W.2⟩).presheaf.map
        (eqToHom h.symm).op
      (((Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered i.ker)).cover.f ⟨W.1, W.2⟩).app
        ((Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1)
        (ψ.app W.1 t)) =
      (Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk (i.ker.ideal W) 1
        ⟨Scheme.Modules.Hom.app i.ker.sheafι W.1 t, by
          have hmem := i.ker.sheafι_app_mem W.1 t
          rw [i.ker.sections_eq_ideal W] at hmem
          rwa [pow_one]⟩))
    (fU : i.normalCone ⟶ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).glued)
    (hfU : fU ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase = i.normalConeToBase ≫ i)
    (g : S ⟶ U) (α : S ⟶ i.normalCone) (hα : α ≫ i.normalConeToBase = g)
    (W : P.affineOpens)
    (χ : S ⟶ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.X ⟨W.1, W.2⟩)
    (hαf : α ≫ fU = χ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W)
    (x : ↥(i.ker.ideal W ^ 1))
    (xI : Γ(i.ker.sheaf, W.1))
    (hxI : i.ker.sheafι.app W.1 xI = (x : Γ(P, W.1)))
    (m'' : i.ker.sheaf ⟶ (Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pushforward g).obj (𝟙_ S.Modules)))
    (A'U : i.ker.sheaf ⟶ (Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pushforward i.normalConeToBase).obj (𝟙_ i.normalCone.Modules)))
    (hm''eq : m'' = A'U ≫ (Scheme.Modules.pushforward i).map
      (Scheme.Hom.pushforwardStructureAlgebraMap α hα).hom.hom)
    (hA'Uapp : A'U.app W.1 (xI) = fU.appLE
      ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) (i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1))
      (congrArg (fun h => h ⁻¹ᵁ W.1) hfU).ge (ψ.app W.1 (xI)))
    (hS : ∀ s : Γ(i.normalCone, i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1)),
      α.appLE (i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1)) (g ⁻¹ᵁ (i ⁻¹ᵁ W.1))
        (congrArg (fun h => h ⁻¹ᵁ W.1) (congrArg (· ≫ i) hα.symm)).le s =
        ((Scheme.Modules.pushforward i).map
          (Scheme.Hom.pushforwardStructureAlgebraMap α hα).hom.hom).app W.1 s) :
    m''.app W.1 (xI) =
      S.presheaf.map (g ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
        (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))) := by
  set sbar := (Scheme.ΓSpecIso (unop ((affineZariskiSiteToInducedOpens.op ⋙
      gradedPresheaf i.ker).rightOp.obj ⟨W.1, W.2⟩))).inv
    (Ideal.AssociatedGraded.mk (i.ker.ideal W) 1 x) with hsbar
  have htop : ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f ⟨W.1, W.2⟩) ⁻¹ᵁ ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) = ⊤ := by
    haveI : IsOpenImmersion ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f ⟨W.1, W.2⟩) :=
      (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.map_prop _
    exact (congrArg (fun V => ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f ⟨W.1, W.2⟩) ⁻¹ᵁ V)
      (Scheme.AffineZariskiSite.relativeGluingData_toBase_preimage
        (H := gradedStructureMap_coequifibered i.ker) ⟨W.1, W.2⟩)).trans
      (Scheme.Hom.preimage_opensRange _)
  have hmk : (⟨i.ker.sheafι.app W.1 xI, by
      have hmem := i.ker.sheafι_app_mem W.1 xI
      rw [i.ker.sections_eq_ideal W] at hmem
      rwa [pow_one]⟩ : ↥(i.ker.ideal W ^ 1)) = x := by
    exact Subtype.ext hxI
  have hcover : ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f ⟨W.1, W.2⟩).app ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1)
        (ψ.app W.1 xI) =
      ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.X ⟨W.1, W.2⟩).presheaf.map (eqToHom htop).op sbar := by
    have h1 := hψ W xI htop
    rw [hmk] at h1
    have h2 := congrArg ((((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker))).cover.X ⟨W.1, W.2⟩).presheaf.map
      (eqToHom htop).op) h1
    simp only [← Functor.map_comp_apply] at h2
    exact h2
  have step1 : m''.app W.1 xI = α.appLE (i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1)) (g ⁻¹ᵁ (i ⁻¹ᵁ W.1)) (congrArg (fun h => h ⁻¹ᵁ W.1) (congrArg (· ≫ i) hα.symm)).le (A'U.app W.1 xI) := by
    rw [hm''eq]
    show ((Scheme.Modules.pushforward i).map
        (Scheme.Hom.pushforwardStructureAlgebraMap α hα).hom.hom).app W.1
        (A'U.app W.1 xI) = _
    exact (hS _).symm
  have hnatα : α.app (i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1))
        (i.normalCone.presheaf.map (homOfLE (congrArg (fun h => h ⁻¹ᵁ W.1) hfU).ge).op
          (fU.app ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) (ψ.app W.1 xI))) =
      S.presheaf.map ((TopologicalSpace.Opens.map α.base).map (homOfLE (congrArg (fun h => h ⁻¹ᵁ W.1) hfU).ge)).op
        ((α ≫ fU).app ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) (ψ.app W.1 xI)) := by
    have hn := ConcreteCategory.congr_hom
      (Scheme.Hom.naturality α (homOfLE (congrArg (fun h => h ⁻¹ᵁ W.1) hfU).ge).op)
      (fU.app ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) (ψ.app W.1 xI))
    exact hn
  have hopenαχ : ((TopologicalSpace.Opens.map χ.base).obj (((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W) ⁻¹ᵁ ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1))) =
      ((TopologicalSpace.Opens.map α.base).obj (fU ⁻¹ᵁ ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1))) :=
    congrArg (fun h => h ⁻¹ᵁ W.1) (congrArg (· ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase) hαf.symm)
  have hnχ : χ.app ((((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W) ⁻¹ᵁ ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1)))
        (((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.X ⟨W.1, W.2⟩).presheaf.map (eqToHom htop).op sbar) =
      S.presheaf.map ((TopologicalSpace.Opens.map χ.base).map (eqToHom htop)).op (χ.appTop sbar) := by
    have hn := ConcreteCategory.congr_hom
      (Scheme.Hom.naturality χ (eqToHom htop).op) sbar
    exact hn
  have hfin : S.presheaf.map (homOfLE (congrArg (fun h => h ⁻¹ᵁ W.1) (congrArg (· ≫ i) hα.symm)).le).op
        (S.presheaf.map ((TopologicalSpace.Opens.map α.base).map (homOfLE (congrArg (fun h => h ⁻¹ᵁ W.1) hfU).ge)).op
          (S.presheaf.map (eqToHom hopenαχ.symm).op
            (S.presheaf.map ((TopologicalSpace.Opens.map χ.base).map (eqToHom htop)).op
              (χ.appTop sbar)))) =
      S.presheaf.map (g ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
        (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))) := by
    set φχ := ((TopologicalSpace.Opens.map χ.base).map (eqToHom htop)).op with hφχdef
    set φeq := (eqToHom hopenαχ.symm).op with hφeqdef
    set φα := ((TopologicalSpace.Opens.map α.base).map
      (homOfLE (congrArg (fun h => h ⁻¹ᵁ W.1) hfU).ge)).op with hφadef
    set φle := (homOfLE (congrArg (fun h => h ⁻¹ᵁ W.1)
      (congrArg (· ≫ i) hα.symm)).le).op with hφledef
    exact (Functor.map_comp_apply _ _ _ _).symm.trans
      ((Functor.map_comp_apply _ _ _ _).symm.trans
        ((Functor.map_comp_apply _ _ _ _).symm.trans
          ((congrArg (fun φ => S.presheaf.map φ (χ.appTop sbar))
            (Subsingleton.elim _ _)).trans rfl)))
  rw [step1, hA'Uapp]
  show S.presheaf.map (homOfLE (congrArg (fun h => h ⁻¹ᵁ W.1) (congrArg (· ≫ i) hα.symm)).le).op
      (α.app (i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1))
        (i.normalCone.presheaf.map (homOfLE (congrArg (fun h => h ⁻¹ᵁ W.1) hfU).ge).op
          (fU.app ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) (ψ.app W.1 xI)))) =
    S.presheaf.map (g ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
      (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)))
  rw [hnatα]
  have ecomp : ((χ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W).app ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) (ψ.app W.1 xI)) =
      χ.app (((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W) ⁻¹ᵁ ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1)) (((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f ⟨W.1, W.2⟩).app ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) (ψ.app W.1 xI)) :=
    ConcreteCategory.congr_hom (Scheme.Hom.comp_app χ ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W) ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1)) (ψ.app W.1 xI)
  have E : ((α ≫ fU).app ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) (ψ.app W.1 xI)) =
      S.presheaf.map (eqToHom hopenαχ.symm).op
        (χ.app (((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W) ⁻¹ᵁ ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1)) (((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.X ⟨W.1, W.2⟩).presheaf.map (eqToHom htop).op sbar)) := by
    rw [← hcover, ← ecomp]
    have hmapheq : ∀ {U V : S.Opens} (h : U = V) (y : Γ(S, V)),
        HEq (S.presheaf.map (eqToHom h).op y) y := by
      intro U V h y
      cases h
      simp
    have hHEq : HEq ((α ≫ fU).app ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) (ψ.app W.1 xI))
        (S.presheaf.map (eqToHom hopenαχ.symm).op ((χ ≫ (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W).app ((Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) (ψ.app W.1 xI))) := by
      rw [hαf]
      exact (hmapheq hopenαχ.symm _).symm
    exact eq_of_heq hHEq
  rw [E, hnχ]
  exact hfin

end HodgeAtoms.Stack
