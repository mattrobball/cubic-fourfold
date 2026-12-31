module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftPair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftReduction_existsUnique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
import TauCeti.AlgebraicGeometry.Stack.Yoneda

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

set_option hygiene false in
set_option quotPrecheck false in
local notation "StackDiagonal" p:max => relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) p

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







set_option maxHeartbeats 2400000 in
/-- Form the square comparing the two lifts to the diagonal after base change.
The two projections of its reduction cell are the original identifications
with the closed test point, composed with the diagonal projection cells. -/
theorem squareZeroBaseChangedLiftPairSquare_exists
    {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (x y : LiftOf i p g h' γ T T') :
    let Y := BaseChanged p h'
    let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h'
    let D := twoFibreProductStack q q
    let δ : StackInGroupoids.Hom Y D := StackDiagonal q
    let t := (squareZeroBaseChangedPoint i p g h' γ).1
    let pair := squareZeroBaseChangedLiftPair i p g h' γ x y
    let αx := (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x).exists.choose
    let αy := (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ y).exists.choose
    let idY : Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := 𝟙 _
    let H := (twoFibreProduct_universal.{u, u + 1, u, u + 1} (C := Scheme.{u})
      (F := Y.toSchPseudofunctor) (G := Rep T') (H := Y.toSchPseudofunctor)
      q q Y.toSchPseudofunctor).1 idY idY (Iso.refl (idY ≫ q))
    ∃ (s : Rep T' ⟶ D.toSchPseudofunctor) (θ : t ≫ δ ≅ schemeStackMap i ≫ s)
        (e : TestPoint s T' ≅ pair),
      let c := squareZeroFibreComparison (X := Y) (S := D) i δ t s θ ≪≫
        (restrict D i).mapIso e
      let eL : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q ≅ idY := H.choose_spec.choose
      let eR : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q ≅ idY := H.choose_spec.choose_spec.choose
      let l := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eL ⟨op T⟩)
      let r := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eR ⟨op T⟩)
      c.hom.fst ≫ αx.hom = (l.app (TestPoint t T)).hom ∧
        c.hom.snd ≫ αy.hom = (r.app (TestPoint t T)).hom := by
  intro Y q D δ t pair αx αy idY H
  let s : Rep T' ⟶ D.toSchPseudofunctor :=
    (StackInGroupoids.yonedaEquiv T' D).inverse.obj pair
  have he : TestPoint s T' ≅ pair :=
    (StackInGroupoids.yonedaEquiv T' D).counitIso.app pair
  let eL : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q ≅ idY :=
    H.choose_spec.choose
  let eR : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q ≅ idY :=
    H.choose_spec.choose_spec.choose
  let l := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eL ⟨op T⟩)
  let r := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eR ⟨op T⟩)
  let A : TestPoint (t ≫ δ) T ≅ (restrict D i).obj pair :=
    CategoricalPullback.mkIso (l.app (TestPoint t T) ≪≫ αx.symm)
      (r.app (TestPoint t T) ≪≫ αy.symm) Discrete.hom_eq
  let eci : (component (schemeStackMap i) T).obj (ULift.up (Discrete.mk (𝟙 T))) ≅
      (restrict (schemeStack T') i).obj (ULift.up (Discrete.mk (𝟙 T'))) :=
    eqToIso (congrArg (fun f : T ⟶ T' => ULift.up (Discrete.mk f))
      ((Category.id_comp i).trans (Category.comp_id i).symm))
  let τs : TestPoint (schemeStackMap i ≫ s) T ≅ (restrict D i).obj (TestPoint s T') :=
    (component s T).mapIso eci ≪≫
      (Cat.Hom.toNatIso (s.naturality i.op.toLoc)).app _
  let B : TestPoint (t ≫ δ) T ≅ (restrict D i).obj (TestPoint s T') :=
    A ≪≫ ((restrict D i).mapIso he).symm
  let θ : t ≫ δ ≅ schemeStackMap i ≫ s :=
    (StackInGroupoids.yonedaEquiv T D).functor.preimageIso (B ≪≫ τs.symm)
  have hθapp : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op T⟩)).app
      (ULift.up (Discrete.mk (𝟙 T)))).hom = (B ≪≫ τs.symm).hom := by
    have h1 : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op T⟩)).app
        (ULift.up (Discrete.mk (𝟙 T)))).hom =
        (θ.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 T))) := by
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op T⟩)).hom.app
          (ULift.up (Discrete.mk (𝟙 T))) = _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rw [h1]
    have h2 : (θ.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 T))) =
        (StackInGroupoids.yonedaEquiv T D).functor.map θ.hom :=
      (Pseudofunctor.yonedaEvaluation_map (F := D.toSchPseudofunctor) (X := T) θ.hom).symm
    rw [h2]
    have hθdef : θ.hom =
        ((StackInGroupoids.yonedaEquiv T D).functor.preimageIso (X := t ≫ δ)
          (Y := schemeStackMap i ≫ s) (B ≪≫ τs.symm)).hom :=
      rfl
    rw [hθdef, Functor.preimageIso_hom]
    exact Functor.map_preimage _ _
  have hc : squareZeroFibreComparison i δ t s θ = B := by
    apply Iso.ext
    change (((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op T⟩)).app
        (ULift.up (Discrete.mk (𝟙 T)))) ≪≫ τs).hom = B.hom
    rw [Iso.trans_hom, hθapp]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hcA : squareZeroFibreComparison i δ t s θ ≪≫ (restrict D i).mapIso he = A := by
    rw [hc]
    show (A ≪≫ ((restrict D i).mapIso he).symm) ≪≫ (restrict D i).mapIso he = A
    rw [Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  have hfstA : A.hom.fst = (l.app (TestPoint t T)).hom ≫ αx.inv :=
    CategoricalPullback.mkIso_hom_fst (x := TestPoint (t ≫ δ) T)
      (y := (restrict D i).obj pair) (l.app (TestPoint t T) ≪≫ αx.symm)
      (r.app (TestPoint t T) ≪≫ αy.symm) Discrete.hom_eq
  have hsndA : A.hom.snd = (r.app (TestPoint t T)).hom ≫ αy.inv :=
    CategoricalPullback.mkIso_hom_snd (x := TestPoint (t ≫ δ) T)
      (y := (restrict D i).obj pair) (l.app (TestPoint t T) ≪≫ αx.symm)
      (r.app (TestPoint t T) ≪≫ αy.symm) Discrete.hom_eq
  have h1 : (squareZeroFibreComparison i δ t s θ ≪≫
        (restrict D i).mapIso he).hom.fst ≫ αx.hom =
      (l.app (TestPoint t T)).hom := by
    rw [hcA, hfstA]
    exact (Category.assoc _ _ _).trans
      ((congrArg ((l.app (TestPoint t T)).hom ≫ ·) (Iso.inv_hom_id αx)).trans
        (Category.comp_id _))
  have h2 : (squareZeroFibreComparison i δ t s θ ≪≫
        (restrict D i).mapIso he).hom.snd ≫ αy.hom =
      (r.app (TestPoint t T)).hom := by
    rw [hcA, hsndA]
    exact (Category.assoc _ _ _).trans
      ((congrArg ((r.app (TestPoint t T)).hom ≫ ·) (Iso.inv_hom_id αy)).trans
        (Category.comp_id _))
  refine ⟨s, θ, he, ?_⟩
  intro c eL' eR' l' r'
  exact ⟨h1, h2⟩








end BaseChangedLiftingProblem

end HodgeAtoms.Stack
