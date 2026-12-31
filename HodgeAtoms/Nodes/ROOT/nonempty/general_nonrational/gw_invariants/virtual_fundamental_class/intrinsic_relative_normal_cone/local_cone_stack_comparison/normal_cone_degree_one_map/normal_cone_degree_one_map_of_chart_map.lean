module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.AlgebraicGeometry.RelativeSpec.Basic
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
import TauCeti.AlgebraicGeometry.Modules.Algebra.Functoriality
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_degree_one_map.normal_cone_degree_one_map_of_chart_map_section

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open MonoidalCategory HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

/-- From a degree-one chart map `ψ` on the ambient scheme (its value on every affine
open `W` of `P` is the degree-one class, as in `normalConeDegreeOneChartMap`), the
degree-one linear form on the normal cone exists, and on affine test schemes its
adjoint sends each `x` in the ideal to the restriction of `χ*([x])` in any chart
factorization through `W`. -/
@[blueprint "normal_cone_degree_one_map_of_chart_map"]
theorem normalConeDegreeOneMapOfChartMap
    {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (ψ : i.ker.sheaf ⟶ (Scheme.Modules.pushforward
        (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered i.ker)).toBase).obj
        (𝟙_ (Scheme.Modules (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered i.ker)).glued)))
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
              rwa [pow_one]⟩)) :
    let C := (Over.mk i.normalConeToBase)
    let D := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    let B := LinearForms i.conormal.obj (UnitModule U)
    ∃ j : yoneda.obj C ⟶ B,
      ∀ (T : Over U), IsAffine T.left → ∀ (c : T ⟶ C) (W : P.affineOpens)
        (χ : T.left ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded)),
        c.left ≫ (Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i)).hom.left ≫
            pullback.fst D.toBase i = χ ≫ D.cover.f W →
        ∀ x : ↥(i.ker.ideal W ^ 1),
          let g := T.hom
          let m : (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) :=
            j.app (op T) c
          let m' := (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
            (m ≫ (Scheme.Modules.pullbackObjUnitIso g).hom)
          let m'' := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
            (i.conormalObjIsoPullbackKer.inv ≫ m')
          let xI := i.ker.sectionMk (x : Γ(P, W.1))
            (by simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x.property)
          m''.app W.1 xI =
            T.left.presheaf.map (g ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op
              (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x))) := by
  intro C D B
  set e := Classical.choice (HodgeAtoms.normalConeOverIsoAmbientGluing i) with he
  set ψhat := ((Scheme.Modules.pullbackPushforwardAdjunction D.toBase).homEquiv _ _).symm ψ with hψhat
  set fU := e.hom.left ≫ pullback.fst D.toBase i with hfUdef
  have hfU : fU ≫ D.toBase = i.normalConeToBase ≫ i := by
    have hw : e.hom.left ≫ pullback.snd D.toBase i = i.normalConeToBase := e.hom.w
    rw [hfUdef, Category.assoc, pullback.condition, ← Category.assoc, hw]
  set δU : (Scheme.Modules.pullback (i.normalConeToBase ≫ i)).obj i.ker.sheaf ⟶
      𝟙_ C.left.Modules :=
    (Scheme.Modules.pullbackCongr hfU).inv.app i.ker.sheaf ≫
      (Scheme.Modules.pullbackComp fU D.toBase).inv.app i.ker.sheaf ≫
        (Scheme.Modules.pullback fU).map ψhat ≫
          (Scheme.Modules.pullbackObjUnitIso fU).hom with hδU
  set δcompU := (Scheme.Modules.pullbackComp i.normalConeToBase i).hom.app i.ker.sheaf ≫
    δU with hδcompU
  set BU := (Scheme.Modules.pullbackPushforwardAdjunction i.normalConeToBase).homEquiv _ _
    δcompU with hBU
  set A'U := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ BU with hA'U
  set mU' : i.conormal.obj ⟶ (Scheme.Modules.pushforward i.normalConeToBase).obj
      (𝟙_ C.left.Modules) :=
    i.conormalObjIsoPullbackKer.hom ≫ BU with hmU'
  set mU := ((Scheme.Modules.pullbackPushforwardAdjunction i.normalConeToBase).homEquiv _ _).symm
      mU' ≫ (Scheme.Modules.pullbackObjUnitIso i.normalConeToBase).inv with hmU
  set j := (yonedaEquiv (X := C) (F := B)).symm mU with hjdef
  refine ⟨j, ?_⟩
  intro T _hTaff c W χ hc x
  dsimp only
  set m : (PB T).obj i.conormal.obj ⟶ (PB T).obj (UnitModule U) := j.app (op T) c with hm
  set m' := (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
    (m ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom) with hm'
  set m'' := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
    (i.conormalObjIsoPullbackKer.inv ≫ m') with hm''
  set sbar := ((Scheme.ΓSpecIso (CommRingCat.of (i.ker.ideal W).AssociatedGraded)).inv
    (Ideal.AssociatedGraded.mk (i.ker.ideal W) 1 x)) with hsbar
  set xI := i.ker.sectionMk (x : Γ(P, W.1))
    (by simpa only [Scheme.IdealSheafData.sections_eq_ideal, pow_one] using x.property) with hxI
  set α := c.left with hαdef
  have hα : α ≫ i.normalConeToBase = T.hom := c.w
  have hmapp : m = Pseudofunctor.LocallyDiscreteOpToCat.pullHom
      (F := TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor) (f₁ := i.normalConeToBase)
      (f₂ := i.normalConeToBase) mU α T.hom T.hom hα hα := rfl
  have hm''eq : m'' = A'U ≫ (Scheme.Modules.pushforward i).map
      (Scheme.Hom.pushforwardStructureAlgebraMap α hα).hom.hom :=
    chartMapAdjointPullback i T.hom α hα BU m hmapp
  have hαopen : T.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1) ≤ α ⁻¹ᵁ (i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1)) := by
    have h2 : T.hom ≫ i = (α ≫ i.normalConeToBase) ≫ i := congrArg (· ≫ i) hα.symm
    exact (congrArg (fun h => h ⁻¹ᵁ W.1) h2).le
  have hS : ∀ s : Γ(C.left, i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1)),
      α.appLE (i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1)) (T.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)) hαopen s =
        ((Scheme.Modules.pushforward i).map
          (Scheme.Hom.pushforwardStructureAlgebraMap α hα).hom.hom).app W.1 s := by
    intro s
    have h2 := CommMon.sectionsAlgHom_apply
      (f := Scheme.Hom.pushforwardStructureAlgebraMap α hα) (U := i ⁻¹ᵁ W.1) s
    rw [Scheme.Modules.pushforward_map_app i
      (Scheme.Hom.pushforwardStructureAlgebraMap α hα).hom.hom W.1]
    refine Eq.trans ?_ h2
    rw [Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply α hα (i ⁻¹ᵁ W.1) s,
      Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply
        (f := i.normalConeToBase) (U := i ⁻¹ᵁ W.1) (x := s)]
    simp only [Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_symm_apply]
  have hopenU : fU ⁻¹ᵁ (D.toBase ⁻¹ᵁ W.1) = i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1) :=
    congrArg (fun h => h ⁻¹ᵁ W.1) hfU
  have hA'Uapp : A'U.app W.1 xI = fU.appLE (D.toBase ⁻¹ᵁ W.1)
      (i.normalConeToBase ⁻¹ᵁ (i ⁻¹ᵁ W.1)) hopenU.ge (ψ.app W.1 xI) := by
    exact chartMapSectionFormula i ψ fU hfU W xI
  have hxIapp : i.ker.sheafι.app W.1 xI = (x : Γ(P, W.1)) := by
    rw [hxI]
    exact i.ker.sheafι_app_sectionMk _ _
  exact chartMapChartComputation i ψ hψ fU hfU T.hom α hα W χ hc x xI hxIapp m'' A'U
    hm''eq hA'Uapp hS

end HodgeAtoms.Stack
