module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
import TauCeti.AlgebraicGeometry.Modules.Algebra.Functoriality
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack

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

/-- Testing the degree-one chart characterization on affine test schemes suffices:
the equality of sections is local on the preimage of the affine open of P. This
holds for any identification `e` of the normal cone with the pullback of the glued
relative spectrum. -/
@[blueprint "normal_cone_degree_one_map_of_affine"]
theorem normalConeDegreeOneMapOfAffine
    {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (e : (Over.mk i.normalConeToBase : Over U) ≅
      Over.mk (pullback.snd (Scheme.AffineZariskiSite.relativeGluingData
        (gradedStructureMap_coequifibered i.ker)).toBase i))
    (j : yoneda.obj (Over.mk i.normalConeToBase : Over U) ⟶
      LinearForms i.conormal.obj (UnitModule U)) :
    (∀ (T : Over U), IsAffine T.left →
      ∀ (c : T ⟶ (Over.mk i.normalConeToBase : Over U)) (W : P.affineOpens)
        (χ : T.left ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded)),
        c.left ≫ e.hom.left ≫
            pullback.fst
              (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i =
          χ ≫
            (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W →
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
              (χ.appTop ((Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk _ 1 x)))) →
    ∀ (T : Over U) (c : T ⟶ (Over.mk i.normalConeToBase : Over U)) (W : P.affineOpens)
      (χ : T.left ⟶ Spec (CommRingCat.of (i.ker.ideal W).AssociatedGraded)),
      c.left ≫ e.hom.left ≫
          pullback.fst
            (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i =
        χ ≫
          (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W →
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
  intro hyp T c W χ hc x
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
  refine Scheme.OpenCover.ext_elem _ _ T.left.affineCover fun k => ?_
  set ι : T.left.affineCover.X k ⟶ T.left := T.left.affineCover.f k with hι
  set f : Over.mk (ι ≫ T.hom) ⟶ T := Over.homMk ι rfl with hf
  -- The chart factorization for the affine piece: restrict `hc` along the open immersion.
  have hfac : (f ≫ c).left ≫ e.hom.left ≫
      pullback.fst
        (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).toBase i =
      (ι ≫ χ) ≫
        (Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)).cover.f W := by
    have hfleft : f.left = ι := rfl
    simp only [Over.comp_left, hfleft, Category.assoc]
    exact congrArg (ι ≫ ·) hc
  have hw : ι ≫ T.hom = (Over.mk (ι ≫ T.hom)).hom := rfl
  -- Naturality of `j` along the open immersion.
  have hnat : j.app (op (Over.mk (ι ≫ T.hom))) (f ≫ c) =
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom
        (F := TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor) (f₁ := T.hom) (f₂ := T.hom)
        m ι (Over.mk (ι ≫ T.hom)).hom (Over.mk (ι ≫ T.hom)).hom hw hw := by
    have h2 := congrArg (fun ψ => ψ c) (j.naturality f.op)
    exact h2.trans rfl
  -- The cancellation of the composition isomorphism of pullback on the unit module.
  have hcancel : (Scheme.Modules.pullbackComp ι T.hom).hom.app (𝟙_ U.Modules) ≫
      ((Scheme.Modules.pullbackComp ι T.hom).inv.app (𝟙_ U.Modules) ≫
        ((Scheme.Modules.pullback ι).map (Scheme.Modules.pullbackObjUnitIso T.hom).hom ≫
          (Scheme.Modules.pullbackObjUnitIso ι).hom)) =
    ((Scheme.Modules.pullback ι).map (Scheme.Modules.pullbackObjUnitIso T.hom).hom ≫
      (Scheme.Modules.pullbackObjUnitIso ι).hom) := by
    rw [← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]
  -- Pulling back the functional transposes to `m''` followed by pullback of functions.
  have htail : (Scheme.Modules.pullback ι).map m ≫
      (Scheme.Modules.pullbackComp ι T.hom).hom.app (𝟙_ U.Modules) ≫
        (Scheme.Modules.pullbackCongr hw).hom.app (𝟙_ U.Modules) ≫
          (Scheme.Modules.pullbackObjUnitIso (Over.mk (ι ≫ T.hom)).hom).hom =
      (Scheme.Modules.pullback ι).map (m ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom) ≫
        (Scheme.Modules.pullbackObjUnitIso ι).hom := by
    rw [Functor.map_comp, Scheme.Modules.pullbackObjUnitIso_congr hw,
      ← Scheme.Modules.pullbackObjUnitIso_comp ι T.hom, hcancel]
    exact (Category.assoc _ _ _).symm
  -- Pulling back the functional transposes to `m''` followed by pullback of functions.
  have hpiece : (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
      (i.conormalObjIsoPullbackKer.inv ≫
        (Scheme.Modules.pullbackPushforwardAdjunction (Over.mk (ι ≫ T.hom)).hom).homEquiv _ _
          (j.app (op (Over.mk (ι ≫ T.hom))) (f ≫ c) ≫
            (Scheme.Modules.pullbackObjUnitIso (Over.mk (ι ≫ T.hom)).hom).hom)) =
    m'' ≫ (Scheme.Modules.pushforward i).map
      (Scheme.Hom.pushforwardStructureAlgebraMap ι hw).hom.hom := by
    rw [hnat, TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_pullHom m ι
      (Over.mk (ι ≫ T.hom)).hom (Over.mk (ι ≫ T.hom)).hom hw hw]
    have hassoc :
        ((Scheme.Modules.pullbackCongr hw).inv.app i.conormal.obj ≫
          (Scheme.Modules.pullbackComp ι T.hom).inv.app i.conormal.obj ≫
            (Scheme.Modules.pullback ι).map m ≫
              (Scheme.Modules.pullbackComp ι T.hom).hom.app (𝟙_ U.Modules) ≫
                (Scheme.Modules.pullbackCongr hw).hom.app (𝟙_ U.Modules)) ≫
      (Scheme.Modules.pullbackObjUnitIso (Over.mk (ι ≫ T.hom)).hom).hom =
      (Scheme.Modules.pullbackCongr hw).inv.app i.conormal.obj ≫
        ((Scheme.Modules.pullbackComp ι T.hom).inv.app i.conormal.obj ≫
          ((Scheme.Modules.pullback ι).map m ≫
            ((Scheme.Modules.pullbackComp ι T.hom).hom.app (𝟙_ U.Modules) ≫
              ((Scheme.Modules.pullbackCongr hw).hom.app (𝟙_ U.Modules) ≫
                (Scheme.Modules.pullbackObjUnitIso (Over.mk (ι ≫ T.hom)).hom).hom)))) := rfl
    have hstepA := congrArg (fun w => (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
      (i.conormalObjIsoPullbackKer.inv ≫
        (Scheme.Modules.pullbackPushforwardAdjunction (Over.mk (ι ≫ T.hom)).hom).homEquiv _ _ w)) hassoc
    have hstepB := congrArg (fun w => (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
      (i.conormalObjIsoPullbackKer.inv ≫
        (Scheme.Modules.pullbackPushforwardAdjunction (Over.mk (ι ≫ T.hom)).hom).homEquiv _ _
          ((Scheme.Modules.pullbackCongr hw).inv.app i.conormal.obj ≫
            ((Scheme.Modules.pullbackComp ι T.hom).inv.app i.conormal.obj ≫ w)))) htail
    have htrans : (Scheme.Modules.pullbackPushforwardAdjunction (Over.mk (ι ≫ T.hom)).hom).homEquiv _ _
        ((Scheme.Modules.pullbackCongr hw).inv.app i.conormal.obj ≫
          ((Scheme.Modules.pullbackComp ι T.hom).inv.app i.conormal.obj ≫
            ((Scheme.Modules.pullback ι).map
              (m ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom) ≫
                (Scheme.Modules.pullbackObjUnitIso ι).hom))) =
      (Scheme.Modules.pullbackPushforwardAdjunction T.hom).homEquiv _ _
        (m ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom) ≫
        (Scheme.Hom.pushforwardStructureAlgebraMap ι hw).hom.hom :=
      AlgebraicGeometry.Scheme.Hom.pullbackPushforwardAdjunction_homEquiv_pullback_map ι hw
        i.conormal.obj (m ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).hom)
    exact Eq.trans hstepA (Eq.trans hstepB (Eq.trans
      (congrArg (fun w => (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _
        (i.conormalObjIsoPullbackKer.inv ≫ w)) htrans) (by
      rw [← hm']
      exact Adjunction.homEquiv_naturality_right
        (adj := Scheme.Modules.pullbackPushforwardAdjunction i)
        (f := (Scheme.Hom.conormalObjIsoPullbackKer i).inv ≫ m')
        (g := (Scheme.Hom.pushforwardStructureAlgebraMap ι hw).hom.hom))))
  -- The pullback of a section along the open immersion is the action of the pulled-back
  -- function-algebra map on sections.
  have hS : ∀ (s : Γ(T.left, T.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1))),
      ι.app (T.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)) s =
      ((Scheme.Modules.pushforward i).map
        (Scheme.Hom.pushforwardStructureAlgebraMap ι hw).hom.hom).app W.1 s := by
    intro s
    have h2 := CommMon.sectionsAlgHom_apply
      (f := Scheme.Hom.pushforwardStructureAlgebraMap ι hw) (U := i ⁻¹ᵁ W.1) s
    rw [Scheme.Modules.pushforward_map_app i
      (Scheme.Hom.pushforwardStructureAlgebraMap ι hw).hom.hom W.1]
    refine Eq.trans ?_ h2
    rw [Scheme.Hom.sectionsAlgHom_pushforwardStructureAlgebraMap_apply ι hw (i ⁻¹ᵁ W.1) s,
      Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_apply
        (f := T.hom) (U := i ⁻¹ᵁ W.1) (x := s)]
    simp only [Scheme.Hom.pushforwardStructureAlgebraSectionsRingEquiv_symm_apply]
    exact (CategoryTheory.ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app ι) s).symm
  -- The right side of the goal pulls back to the piece's right side.
  have hR : ι.app (T.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1))
      (T.left.presheaf.map (T.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op (χ.appTop sbar)) =
    (Over.mk (ι ≫ T.hom)).left.presheaf.map
      ((ι ≫ T.hom) ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op ((ι ≫ χ).appTop sbar) := by
    have hn := CategoryTheory.ConcreteCategory.congr_hom
      (Scheme.Hom.naturality ι (T.hom ⁻¹ᵁ (i ⁻¹ᵁ W.1)).leTop.op)
      (χ.appTop sbar)
    simp only [ConcreteCategory.comp_apply] at hn
    rw [Scheme.Hom.comp_appTop]
    simp only [ConcreteCategory.comp_apply]
    exact hn
  refine (hS _).trans ?_
  refine Eq.trans ?_ hR.symm
  have haff : IsAffine (Over.mk (ι ≫ T.hom)).left :=
    inferInstanceAs (IsAffine (T.left.affineCover.X k))
  refine Eq.trans ?_ (hyp (Over.mk (ι ≫ T.hom)) haff (f ≫ c) W (ι ≫ χ) hfac x)
  have h := CategoryTheory.ConcreteCategory.congr_hom
    (congrArg (fun ψ => ψ.app W.1) hpiece) xI
  exact h.symm

end HodgeAtoms.Stack
