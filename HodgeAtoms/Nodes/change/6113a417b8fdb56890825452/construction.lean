module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Differentials.Presheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Continuous

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open PresheafOfModulesOfCommRing PresheafOfModulesOfCommRing.DifferentialsConstruction

universe u v w

namespace HodgeAtoms

section RingSheaves

variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {S R : Sheaf J CommRingCat.{u}}

def differentialPresheafOverIso (α : S ⟶ R) (V : C)
    [(J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] :
    ((PresheafOfModules.pushforward (F := Over.forget V)
      (𝟙 ((TauCeti.SheafOfModules.ringCatSheaf R).over V).obj)).obj
        (relativeDifferentials' α.hom)) ≅
      relativeDifferentials' ((J.overPullback CommRingCat.{u} V).map α).hom :=
  PresheafOfModules.isoMk
    (fun T => ModuleCat.restrictScalarsId'App _ rfl ((relativeDifferentials' α.hom).obj
      ((Over.forget V).op.obj T)))
    (fun {_ _} _ => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison between restricting the module of differentials to a
slice site and forming differentials of the restricted ring morphism. -/
def sheafDifferentialPairOverIso (α : S ⟶ R) (V : C)
    [HasWeakSheafify (J.over V) AddCommGrpCat.{u}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [(J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] :
    (sheafDifferentialPair α).1.over V ≅
      (sheafDifferentialPair ((J.overPullback CommRingCat.{u} V).map α)).1 := by
  let R₀ := TauCeti.SheafOfModules.ringCatSheaf R
  let η := PresheafOfModules.sheafification (R := R₀.over V) (𝟙 (R₀.over V).obj)
  exact TauCeti.SheafOfModules.overSheafificationIso R₀ (relativeDifferentials' α.hom) V ≪≫
    η.mapIso (differentialPresheafOverIso α V)


set_option maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse comparison for a slice site carries its universal differential to the
restriction of the original differential, on every object of that slice site. -/
theorem sheafDifferentialPairOverIso_inv_d (α : S ⟶ R) (V : C)
    [HasWeakSheafify (J.over V) AddCommGrpCat.{u}]
    [(J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [(J.over V).HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    (T : (Over V)ᵒᵖ) (x : R.obj.obj ((Over.forget V).op.obj T)) :
    (sheafDifferentialPairOverIso α V).inv.val.app T
        ((sheafDifferentialPair ((J.overPullback CommRingCat.{u} V).map α)).2.d x) =
      (sheafDifferentialPair α).2.d (X := (Over.forget V).op.obj T) x := by
  let R₀ := TauCeti.SheafOfModules.ringCatSheaf R
  let P := relativeDifferentials' α.hom
  let Q := relativeDifferentials' ((J.overPullback CommRingCat.{u} V).map α).hom
  let e := differentialPresheafOverIso α V
  let a := PresheafOfModules.sheafificationAdjunction (𝟙 (R₀.over V).obj)
  let i := TauCeti.SheafOfModules.overSheafificationIso R₀ P V
  let p := TauCeti.SheafOfModules.pushforwardToSheafify
    (J := J.over V) (K := J) (Over.forget V) R₀ P
  have hi : a.homEquiv _ _ i.inv = p := by
    have h : i.inv = (a.homEquiv _ _).symm p := by
      rw [Adjunction.homEquiv_counit]
      simpa only [TauCeti.SheafOfModules.sheafificationIso_hom] using
        TauCeti.SheafOfModules.overSheafificationIso_inv R₀ P V
    rw [h, Equiv.apply_symm_apply]
  have hu : a.unit.app Q ≫ ((PresheafOfModules.sheafification (𝟙 (R₀.over V).obj)).map e.inv).val ≫ i.inv.val = e.inv ≫ p := by
    calc
      _ = e.inv ≫ a.unit.app _ ≫ i.inv.val := by
        rw [← Category.assoc]
        exact congrArg (· ≫ i.inv.val) (a.unit.naturality e.inv).symm |>.trans
          (Category.assoc _ _ _)
      _ = e.inv ≫ p := by
        rw [← hi, Adjunction.homEquiv_unit]
        rfl
  let z := (derivation' ((J.overPullback CommRingCat.{u} V).map α).hom).d x
  have hz := congrArg (fun k : Q ⟶ _ => k.app T z) hu
  change (sheafDifferentialPairOverIso α V).inv.val.app T
      ((sheafDifferentialPair ((J.overPullback CommRingCat.{u} V).map α)).2.d x) =
    p.app T z at hz
  refine hz.trans ?_
  let F := Over.forget V
  have hp := TauCeti.SheafOfModules.toPresheaf_map_pushforwardToSheafify
    (J := J.over V) (K := J) F R₀ P
  have hpt := congrArg (fun k => k.app T) hp
  have hpx := congrArg (fun k : AddCommGrpCat.of (Q.obj T) ⟶ _ => k z) hpt
  exact hpx


end RingSheaves


end HodgeAtoms
