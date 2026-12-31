module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftPoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedPoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.two_fibre_product_universal_comm_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


set_option quotPrecheck false in
local notation "Fibre" X:max T:max => (StackInGroupoids.toSchPseudofunctor X).obj (.mk (op T))
set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor
set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor



set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor


namespace RelativeDmCotangentPresentationMap

variable {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)



end RelativeDmCotangentPresentationMap










section

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)


variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]









end





section RingedIsoHelpers

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}



end RingedIsoHelpers






set_option quotPrecheck false in
local notation "TestPoint" g:max T:max =>
  (component g T).obj (ULift.up (Discrete.mk (𝟙 T)))

set_option quotPrecheck false in
local notation "LiftOf" i:max p:max g:max h:max γ:max T:max T':max =>
  squareZeroLiftCategory i p (TestPoint g T) (TestPoint h T')
    (squareZeroFibreComparison i p g h γ)


section

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B P : Sheaf τ CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]



end

section

variable {M : Type*} [Category M] [Abelian M] [HasDerivedCategory M]



end




section DerivedDifference

variable {M : Type*} [Category M] [Abelian M] [HasDerivedCategory M]



end DerivedDifference

section TopDegreePullback

universe w

open CategoryTheory.Sheaf

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {J' : GrothendieckTopology D}
  {A : Sheaf J CommRingCat.{w}} {B : Sheaf J' CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf A))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]




end TopDegreePullback





section DmDiagonal







end DmDiagonal

section BaseChangedLiftingProblem

set_option quotPrecheck false in
local notation "BaseChanged" p:max h:max => twoFibreProductStack p h






set_option maxHeartbeats 1800000 in
/-- For an object of the fixed-diagram lift category, the original reduction
isomorphism specifies its reduction in the 2-fibre product stack after base
change. Its other projection is determined in the discrete fibre of the
scheme representing the base. -/
theorem squareZeroBaseChangedLiftReduction_existsUnique
    {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (x : LiftOf i p g h' γ T T') :
    let Y := BaseChanged p h'
    let t := squareZeroBaseChangedPoint i p g h' γ
    let idT : Fibre (schemeStack T) T := ULift.up (Discrete.mk (𝟙 T))
    let pr := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h'
    let α := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp t.2.1 ⟨op T⟩)).app idT
    let C := CategoricalPullback (component p T) (restrict S i)
    let d : C := ⟨TestPoint g T, TestPoint h' T', squareZeroFibreComparison i p g h' γ⟩
    let z : CategoricalPullback
        ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
          (squareZeroLiftComparisonSquare i p))
        ((Functor.const (Discrete PUnit.{1})).obj d) := x
    let π₁ := CategoricalPullback.π₁ (component p T) (restrict S i)
    ∃! e : (restrict Y i).obj (squareZeroBaseChangedLiftPoint i p g h' γ x) ≅ TestPoint t.1 T,
      (component pr T).map e.hom ≫ α.hom = (π₁.mapIso z.iso).hom := by
  intro Y t idT pr α C d z π₁
  have hcomm := twoFibreProduct_universal_comm_app p h' (Rep T) γ
    t.1 t.2.1 t.2.2 (squareZeroBaseChangedPoint_comm i p g h' γ) ⟨op T⟩ idT
  let β := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp t.2.2 ⟨op T⟩)).app idT
  let ebase : (component (schemeStackMap i) T).obj idT ≅
      (restrict (schemeStack T') i).obj (ULift.up (Discrete.mk (𝟙 T'))) :=
    eqToIso (congrArg (fun f : T ⟶ T' => ULift.up (Discrete.mk f))
      ((Category.id_comp i).trans (Category.comp_id i).symm))
  have hαhom : α.hom = (t.2.1.hom.as.app ⟨op T⟩).toNatTrans.app idT := by
    change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp t.2.1 ⟨op T⟩)).app idT).hom =
      (t.2.1.hom.as.app ⟨op T⟩).toNatTrans.app idT
    simp
  have hβhom : β.hom = (t.2.2.hom.as.app ⟨op T⟩).toNatTrans.app idT := by
    change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp t.2.2 ⟨op T⟩)).app idT).hom =
      (t.2.2.hom.as.app ⟨op T⟩).toNatTrans.app idT
    simp
  have hcomm' : (component p T).map α.hom ≫
        (γ.hom.as.app ⟨op T⟩).toNatTrans.app idT =
      ((t.1.app ⟨op T⟩).toFunctor.obj idT).iso.hom ≫ (component h' T).map β.hom := by
    rw [hαhom, hβhom]; exact hcomm
  have hB : ((t.1.app ⟨op T⟩).toFunctor.obj idT).iso.hom =
      (component p T).map α.hom ≫ (γ.hom.as.app ⟨op T⟩).toNatTrans.app idT ≫
        (component h' T).map β.inv := by
    rw [← Category.assoc ((component p T).map α.hom)
      ((γ.hom.as.app ⟨op T⟩).toNatTrans.app idT) ((component h' T).map β.inv)]
    apply (Iso.eq_comp_inv ((component h' T).mapIso β)).mpr
    simp only [Functor.mapIso_hom]
    exact hcomm'.symm
  have hz' : (component p T).map (π₁.mapIso z.iso).hom ≫ d.iso.hom =
      ((Cat.Hom.toNatIso (p.naturality i.op.toLoc)).app z.fst).hom ≫
        (restrict S i).map
          ((CategoricalPullback.π₂ (component p T) (restrict S i)).mapIso z.iso).hom :=
    z.iso.hom.w
  have hd : d.iso.hom = (γ.hom.as.app ⟨op T⟩).toNatTrans.app idT ≫
      (component h' T).map ebase.hom ≫
        ((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app
          (ULift.up (Discrete.mk (𝟙 T')))).hom := by
    have hγhom : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp γ ⟨op T⟩)).app idT).hom =
        (γ.hom.as.app ⟨op T⟩).toNatTrans.app idT := by
      simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp γ ⟨op T⟩)).app idT).hom ≫
        (((component h' T).mapIso ebase) ≪≫
          ((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app
            (ULift.up (Discrete.mk (𝟙 T'))))).hom =
      (γ.hom.as.app ⟨op T⟩).toNatTrans.app idT ≫ (component h' T).map ebase.hom ≫
        ((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app
          (ULift.up (Discrete.mk (𝟙 T')))).hom
    rw [hγhom, Iso.trans_hom, Functor.mapIso_hom]
    rfl
  rw [hd] at hz'
  have hz0 : (component p T).map (π₁.mapIso z.iso).hom ≫
        (γ.hom.as.app ⟨op T⟩).toNatTrans.app idT =
      ((Cat.Hom.toNatIso (p.naturality i.op.toLoc)).app z.fst).hom ≫
        (restrict S i).map
          ((CategoricalPullback.π₂ (component p T) (restrict S i)).mapIso z.iso).hom ≫
        ((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app
          (ULift.up (Discrete.mk (𝟙 T')))).inv ≫ (component h' T).map ebase.inv := by
    rw [← Category.assoc ((Cat.Hom.toNatIso (p.naturality i.op.toLoc)).app z.fst).hom
        ((restrict S i).map
          ((CategoricalPullback.π₂ (component p T) (restrict S i)).mapIso z.iso).hom)
        ((((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app
            (ULift.up (Discrete.mk (𝟙 T')))).inv ≫ (component h' T).map ebase.inv)),
      ← Category.assoc (((Cat.Hom.toNatIso (p.naturality i.op.toLoc)).app z.fst).hom ≫
          ((restrict S i).map
            ((CategoricalPullback.π₂ (component p T) (restrict S i)).mapIso z.iso).hom))
        (((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app
            (ULift.up (Discrete.mk (𝟙 T')))).inv)
        ((component h' T).map ebase.inv)]
    simp only [← Functor.mapIso_inv]
    apply (Iso.eq_comp_inv _).mpr
    apply (Iso.eq_comp_inv _).mpr
    exact (Category.assoc ((component p T).map (π₁.mapIso z.iso).hom ≫
        (γ.hom.as.app ⟨op T⟩).toNatTrans.app idT)
      (((component h' T).mapIso ebase).hom)
      (((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app
          (ULift.up (Discrete.mk (𝟙 T')))).hom)).trans
      ((Category.assoc ((component p T).map (π₁.mapIso z.iso).hom)
        ((γ.hom.as.app ⟨op T⟩).toNatTrans.app idT)
        ((((component h' T).mapIso ebase).hom) ≫
          (((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app
              (ULift.up (Discrete.mk (𝟙 T')))).hom))).trans hz')
  have hA : ((restrict Y i).obj (squareZeroBaseChangedLiftPoint i p g h' γ x)).iso.hom =
      ((Cat.Hom.toNatIso (p.naturality i.op.toLoc)).app z.fst).hom ≫
        (restrict S i).map
          ((CategoricalPullback.π₂ (component p T) (restrict S i)).mapIso z.iso).hom ≫
        ((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app
          (ULift.up (Discrete.mk (𝟙 T')))).inv := by
    have h := twoFibreProduct_map_obj_iso_hom.{u, u + 1, u, u + 1} p h' i.op
      (squareZeroBaseChangedLiftPoint i p g h' γ x)
    exact h
  refine ⟨CategoricalPullback.mkIso ((π₁.mapIso z.iso) ≪≫ α.symm) (ebase.symm ≪≫ β.symm) ?_, ?_, ?_⟩
  · have step1 : (component p T).map ((π₁.mapIso z.iso) ≪≫ α.symm).hom ≫
          ((t.1.app ⟨op T⟩).toFunctor.obj idT).iso.hom =
        (component p T).map (π₁.mapIso z.iso).hom ≫
          (γ.hom.as.app ⟨op T⟩).toNatTrans.app idT ≫ (component h' T).map β.inv := by
          rw [hB]
          exact (Category.assoc ((component p T).map ((π₁.mapIso z.iso) ≪≫ α.symm).hom)
            ((component p T).map α.hom)
            (((γ.hom.as.app ⟨op T⟩).toNatTrans.app idT) ≫ (component h' T).map β.inv)).symm.trans
            (congrArg (· ≫ ((γ.hom.as.app ⟨op T⟩).toNatTrans.app idT) ≫
                (component h' T).map β.inv)
              ((Functor.map_comp _ _ _).symm.trans (congrArg ((component p T).map ·)
                ((Category.assoc (π₁.mapIso z.iso).hom α.inv α.hom).trans
                  ((congrArg ((π₁.mapIso z.iso).hom ≫ ·) (Iso.inv_hom_id α)).trans
                    (Category.comp_id _))))))
    have step2 : (component p T).map (π₁.mapIso z.iso).hom ≫
          (γ.hom.as.app ⟨op T⟩).toNatTrans.app idT ≫ (component h' T).map β.inv =
        ((restrict Y i).obj (squareZeroBaseChangedLiftPoint i p g h' γ x)).iso.hom ≫
          (component h' T).map (ebase.symm ≪≫ β.symm).hom := by
          rw [hA]
          rw [← Category.assoc ((Cat.Hom.toNatIso (p.naturality i.op.toLoc)).app z.fst).hom
              ((restrict S i).map
                ((CategoricalPullback.π₂ (component p T) (restrict S i)).mapIso z.iso).hom)
              (((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app
                  (ULift.up (Discrete.mk (𝟙 T')))).inv)]
          apply (Iso.eq_comp_inv (((component h' T).mapIso (ebase.symm ≪≫ β.symm)).symm)).mpr
          apply (Iso.eq_comp_inv ((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app
            (ULift.up (Discrete.mk (𝟙 T'))))).mpr
          simp only [Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
            Functor.map_comp]
          exact (Category.assoc (((component p T).map (π₁.mapIso z.iso).hom ≫
                ((γ.hom.as.app ⟨op T⟩).toNatTrans.app idT) ≫ (component h' T).map β.inv))
              (((component h' T).map β.hom) ≫ (component h' T).map ebase.hom)
              (((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app
                (ULift.up (Discrete.mk (𝟙 T')))).hom)).trans
            ((congrArg ((((component p T).map (π₁.mapIso z.iso).hom ≫
                  ((γ.hom.as.app ⟨op T⟩).toNatTrans.app idT) ≫ (component h' T).map β.inv)) ≫ ·)
                (Category.assoc ((component h' T).map β.hom) ((component h' T).map ebase.hom)
                  (((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app
                    (ULift.up (Discrete.mk (𝟙 T')))).hom))).trans
            ((Category.assoc ((component p T).map (π₁.mapIso z.iso).hom)
                (((γ.hom.as.app ⟨op T⟩).toNatTrans.app idT) ≫ (component h' T).map β.inv)
                (((component h' T).map β.hom) ≫ (component h' T).map ebase.hom ≫
                  (((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app
                    (ULift.up (Discrete.mk (𝟙 T')))).hom))).trans
            ((congrArg (((component p T).map (π₁.mapIso z.iso).hom) ≫ ·)
                (Category.assoc ((γ.hom.as.app ⟨op T⟩).toNatTrans.app idT)
                  ((component h' T).map β.inv)
                  (((component h' T).map β.hom) ≫ (component h' T).map ebase.hom ≫
                    (((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app
                      (ULift.up (Discrete.mk (𝟙 T')))).hom)))).trans
            ((congrArg (fun x => (component p T).map (π₁.mapIso z.iso).hom ≫
                  ((γ.hom.as.app ⟨op T⟩).toNatTrans.app idT) ≫ x)
                (Category.assoc ((component h' T).map β.inv) ((component h' T).map β.hom)
                  (((component h' T).map ebase.hom) ≫
                    (((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app
                      (ULift.up (Discrete.mk (𝟙 T')))).hom))).symm).trans
            ((congrArg (fun x => (component p T).map (π₁.mapIso z.iso).hom ≫
                  ((γ.hom.as.app ⟨op T⟩).toNatTrans.app idT) ≫
                    (x ≫ (component h' T).map ebase.hom ≫
                      (((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app
                        (ULift.up (Discrete.mk (𝟙 T')))).hom)))
                ((CategoryTheory.Functor.map_comp (component h' T) β.inv β.hom).symm.trans
                  ((congrArg ((component h' T).map ·) (Iso.inv_hom_id β)).trans
                    (CategoryTheory.Functor.map_id _ _)))).trans
            ((congrArg (fun x => (component p T).map (π₁.mapIso z.iso).hom ≫
                  ((γ.hom.as.app ⟨op T⟩).toNatTrans.app idT) ≫ x)
                (Category.id_comp (((component h' T).map ebase.hom) ≫
                  (((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app
                    (ULift.up (Discrete.mk (𝟙 T')))).hom)))).trans hz'))))))
    exact step1.trans step2
  · have hpr : ∀ {u v : Fibre Y T} (φ : u ⟶ v), (component pr T).map φ = φ.fst :=
      fun φ => rfl
    dsimp only
    simp only [hpr]
    show ((π₁.mapIso z.iso) ≪≫ α.symm).hom ≫ α.hom = (π₁.mapIso z.iso).hom
    exact (Category.assoc (π₁.mapIso z.iso).hom α.inv α.hom).trans
      ((congrArg ((π₁.mapIso z.iso).hom ≫ ·) (Iso.inv_hom_id α)).trans (Category.comp_id _))
  · intro y hy
    apply Iso.ext
    apply CategoricalPullback.hom_ext
    · have hpr : (component pr T).map y.hom = y.hom.fst := rfl
      rw [hpr] at hy
      show y.hom.fst = (π₁.mapIso z.iso).hom ≫ α.inv
      apply (Iso.eq_comp_inv _).mpr
      exact hy
    · exact Discrete.hom_eq









end BaseChangedLiftingProblem

end HodgeAtoms.Stack
