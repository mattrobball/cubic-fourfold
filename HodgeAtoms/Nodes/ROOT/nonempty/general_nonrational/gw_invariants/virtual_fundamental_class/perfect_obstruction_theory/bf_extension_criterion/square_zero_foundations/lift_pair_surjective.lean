module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChange_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftPairSquare_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentStructureKernelSquareZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleQuotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalCotangent_isLE
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingle_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_etale_diagonal_structure_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_pair_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.lift_pair_cotangent_add
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.point_of_homology_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.dm_ring_lift_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.cotangent_map_zero_of_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.lift_of_base_change_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Every obstruction class is the difference of two lifts

Fix a lift `y` of a square over a square-zero thickening `T'` of an affine scheme `T`. Every class with
values in the square-zero ideal is the class of the pair of `y` and another lift.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor
set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor
set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "TestPoint" g:max T:max =>
  (component g T).obj (ULift.up (Discrete.mk (𝟙 T)))
set_option quotPrecheck false in
local notation "LiftOf" i:max p:max g:max h:max γ:max T:max T':max =>
  squareZeroLiftCategory i p (TestPoint g T) (TestPoint h T')
    (squareZeroFibreComparison i p g h γ)

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
set_option hygiene false in
set_option quotPrecheck false in
local notation "ModuleSheaves" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

variable {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')

set_option hygiene false in
set_option quotPrecheck false in
local notation "Y₀" => twoFibreProductStack p h'
set_option hygiene false in
set_option quotPrecheck false in
local notation "q₀" => (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h' :
  StackInGroupoids.Hom Y₀ (schemeStack T'))
set_option hygiene false in
set_option quotPrecheck false in
local notation "D₀" => twoFibreProductStack (X := Y₀) (Y := schemeStack T') (Z := Y₀) q₀ q₀
set_option hygiene false in
set_option quotPrecheck false in
local notation "δ₀" => (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) q₀ :
  StackInGroupoids.Hom Y₀ D₀)
set_option hygiene false in
set_option quotPrecheck false in
local notation "t₀" => (squareZeroBaseChangedPoint i p g h' γ).1
set_option hygiene false in
set_option quotPrecheck false in
local notation "Universal₀" => (twoFibreProduct_universal.{u, u + 1, u, u + 1} (C := Scheme.{u})
    (F := (Y₀).toSchPseudofunctor) (G := (schemeStack T').toSchPseudofunctor)
    (H := (Y₀).toSchPseudofunctor) q₀ q₀ (Y₀).toSchPseudofunctor).1 (𝟙 _) (𝟙 _)
    (Iso.refl ((𝟙 _) ≫ q₀))

set_option hygiene false in
set_option quotPrecheck false in
local notation "Ydm" => (squareZeroBaseChange_isDeligneMumford hX hS p hp h').1

set_option hygiene false in
set_option quotPrecheck false in
local notation "DiagK" =>
  (dmStackDerivedPullback (X := Y₀) (X' := schemeStack T) t₀ Ydm (SchemeDM T)).obj
  (dmEtaleCotangentComplex (X := Y₀) (S := D₀) δ₀ Ydm hD)
set_option hygiene false in
set_option quotPrecheck false in
local notation "StrI" =>
  (inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T)).structureMap

/-- Let `K` have cohomology in degrees at most `-1`, and let `π : L ⟶ N[1]` be an isomorphism on cohomology in
degree `-1`. Every map `φ : K ⟶ N[1]` gives a map `f` on cohomology in degree `-1` such that `m ≫ π = φ` for
every `m : K ⟶ L` which is `f` on this cohomology. -/
private theorem exists_homology_factor {M : Type (u + 2)} [Category.{u + 1} M] [Abelian M]
    [HasDerivedCategory.{u + 1} M] {K L : DerivedCategory M} (hK : K.IsLE (-1)) (N : M)
    (π : L ⟶ ((DerivedCategory.singleFunctor M 0).obj N)⟦(1 : ℤ)⟧)
    (hπ : IsIso ((DerivedCategory.homologyFunctor M (-1)).map π))
    (φ : K ⟶ ((DerivedCategory.singleFunctor M 0).obj N)⟦(1 : ℤ)⟧) :
    ∃ f : (DerivedCategory.homologyFunctor M (-1)).obj K ⟶ (DerivedCategory.homologyFunctor M (-1)).obj L,
      ∀ m : K ⟶ L, (DerivedCategory.homologyFunctor M (-1)).map m = f → m ≫ π = φ := by
  refine ⟨(DerivedCategory.homologyFunctor M (-1)).map φ ≫
    inv ((DerivedCategory.homologyFunctor M (-1)).map π), fun m hm => ?_⟩
  let eY : ((DerivedCategory.singleFunctor M 0).obj N)⟦(1 : ℤ)⟧ ≅
      (DerivedCategory.singleFunctor M (-1)).obj N :=
    ((DerivedCategory.singleFunctors M).shiftIso 1 (-1) 0 (by simp)).app N
  refine (cancel_mono eY.hom).mp ((homologyToSingle_bijective K (-1) hK N).injective ?_)
  have h : (DerivedCategory.homologyFunctor M (-1)).map (m ≫ π) =
      (DerivedCategory.homologyFunctor M (-1)).map φ := by
    rw [Functor.map_comp, hm, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have h' : (DerivedCategory.homologyFunctor M (-1)).map ((m ≫ π) ≫ eY.hom) =
      (DerivedCategory.homologyFunctor M (-1)).map (φ ≫ eY.hom) :=
    (Functor.map_comp _ _ _).trans ((congrArg (· ≫ _) h).trans (Functor.map_comp _ _ _).symm)
  exact congrArg (· ≫ _) h'

/-- A functor which inverts `a` inverts the composite of `a` with an isomorphism. -/
private theorem isIso_map_comp_iso {A B : Type*} [Category* A] [Category* B] (G : A ⥤ B) {x y z : A}
    (a : x ⟶ y) (b : y ≅ z) (h : IsIso (G.map a)) : IsIso (G.map (a ≫ b.hom)) := by
  rw [Functor.map_comp]
  infer_instance

/-- Replacing the identification of a restricted point along an isomorphism of points. -/
private theorem restriction_trans {A B : Type*} [Category* A] [Category* B] (R : A ⥤ B) {x x' x'' : A}
    {u v w : B} (a : u ⟶ v) (b : v ⟶ R.obj x) (m : x ≅ x') (κ : x' ≅ x'') (r' : R.obj x' ⟶ w)
    (r'' : R.obj x'' ⟶ w) (hκ : R.map κ.hom ≫ r'' = r') {c : u ⟶ w}
    (h : a ≫ b ≫ R.map m.hom ≫ r' = c) : a ≫ b ≫ R.map (m ≪≫ κ).hom ≫ r'' = c := by
  rw [← h, ← hκ, Iso.trans_hom, R.map_comp, Category.assoc]

/-- The two projections of the relative diagonal, with the cells of the universal property, agree after the
projection to the base. -/
private theorem universal_compat :
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (Universal₀).choose_spec.choose q₀ =
      Pseudofunctor.StrongTrans.associator δ₀ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q₀ q₀) q₀ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) δ₀ (twoFibreProductComm.{u, u + 1} q₀ q₀) ≪≫
          (Pseudofunctor.StrongTrans.associator δ₀
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q₀ q₀) q₀).symm ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              (Universal₀).choose_spec.choose_spec.choose q₀ := by
  have h := (Universal₀).choose_spec.choose_spec.choose_spec
  apply Iso.ext
  exact (Category.comp_id _).symm.trans h

/-- The projection from the cotangent complex of the thickening to the ideal placed in degree `-1` is an
isomorphism on cohomology in degree `-1`. -/
private theorem isIso_homology_projection [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))] :
    IsIso ((DerivedCategory.homologyFunctor (ModuleSheaves (schemeStack T)) (-1)).map
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
          (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
        (cotangentSquareZeroQuotientTruncation StrI
          (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom)) := by
  have h := DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app
    (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) (le_refl (-1 : ℤ))
  exact isIso_map_comp_iso _ _ _ h

set_option backward.isDefEq.respectTransparency false in
/-- Let `y` be a lift of a square over a square-zero thickening. Every map from the pulled back cotangent
complex of the relative diagonal to the ideal placed in degree `-1` is the class of the pair of `y` and some
lift `x`. -/
@[blueprint "square_zero_lift_pair_cotangent_surjective"]
theorem exists_squareZeroLiftPair_cotangentMap_eq (hD : IsDeligneMumford D₀)
    (AΔ : RelativeDmCotangentPresentation (X := Y₀) (S := D₀) δ₀)
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T') (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (ModuleSheaves Y₀)]
    [HasDerivedCategory.{u + 1} (ModuleSheaves (schemeStack T))]
    (y : LiftOf i p g h' γ T T')
    (φ : DiagK ⟶ ((DerivedCategory.singleFunctor (ModuleSheaves (schemeStack T)) 0).obj
      (cotangentKernelInQuotientRing.{u + 1} StrI))⟦(1 : ℤ)⟧) :
    ∃ x : LiftOf i p g h' γ T T',
      dmSquareZeroCotangentMap (X := Y₀) (S := D₀) Ydm hD i δ₀ t₀
          (squareZeroBaseChangedLiftPairSquare_exists i p g h' γ y x).choose
          (squareZeroBaseChangedLiftPairSquare_exists i p g h' γ y x).choose_spec.choose AΔ B ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app
            (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
          (cotangentSquareZeroQuotientTruncation StrI
            (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom = φ := by
  have hci : IsClosedImmersion i := hi.1
  have hnil : IsNilpotent (Scheme.Hom.ker i) := ⟨2, hi.2⟩
  have hq := (squareZeroBaseChange_isDeligneMumford hX hS p hp h').2
  have hK := dmEtaleDiagonalCotangent_isLE Ydm q₀ hq hD
  have hKt := (derivedPullbackTopHomology_isIso
    (inducedEtaleRingedToposMorphism (X := Y₀) (X' := schemeStack T) t₀ Ydm (SchemeDM T))
    (dmEtaleCotangentComplex (X := Y₀) (S := D₀) δ₀ Ydm hD) (-1) hK).choose
  let γ₀ := (squareZeroBaseChangedPoint i p g h' γ).2.2 ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap i)).symm
  let C : RelativeDmCotangentPresentation (X := Y₀) (S := schemeStack T') q₀ :=
    RelativeDmCotangentPresentation.ofSmoothAtlas (f := q₀) Ydm (SchemeDM T').isAlgebraicStack
      (SchemeDM T').isAlgebraicStack.nonempty_smoothAtlas.some
  obtain ⟨S₀, hS₀, hS₀'⟩ := exists_ringLift_of_dmSquareZeroCotangentMap_eq_zero (X := Y₀)
    (S := schemeStack T') Ydm (SchemeDM T') i hi q₀ t₀ (𝟙 (Rep T')) γ₀ C B
    ((congrArg (· ≫ _) (dmSquareZeroCotangentMap_eq_zero_of_squareZeroLift i p g h' γ Ydm C B ⟨y⟩)).trans
      zero_comp)
  obtain ⟨P₀, r₀, ⟨e₀⟩, h₀⟩ := exists_point_of_ringLift Ydm i hnil q₀ t₀ γ₀ S₀ hS₀ hS₀'
  obtain ⟨y₀, κ₀, hκ₀⟩ := exists_squareZeroLift_of_point i p g h' γ P₀ r₀ e₀
  let π := (DerivedCategory.TStructure.t.truncGEπ (-1)).app
      (dmEtaleCotangentComplex (schemeStackMap i) (SchemeDM T) (SchemeDM T')) ≫
    (cotangentSquareZeroQuotientTruncation StrI
      (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom
  obtain ⟨f, hf⟩ := exists_homology_factor hKt (cotangentKernelInQuotientRing.{u + 1} StrI) π
    (isIso_homology_projection i hi)
    (φ - dmSquareZeroCotangentMap (X := Y₀) (S := D₀) Ydm hD i δ₀ t₀
      (squareZeroBaseChangedLiftPairSquare_exists i p g h' γ y y₀).choose
      (squareZeroBaseChangedLiftPairSquare_exists i p g h' γ y y₀).choose_spec.choose AΔ B ≫ π)
  obtain ⟨P, r, ⟨e⟩, h⟩ := exists_point_of_homologyMap (W := Y₀) (D := D₀) Ydm hD i hi q₀
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q₀ q₀)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q₀ q₀)
    (@stackTwoFibreProductCartesianCell_isTwoCartesian.{u} Y₀ (schemeStack T') Y₀ q₀ q₀) δ₀
    (Universal₀).choose_spec.choose (Universal₀).choose_spec.choose_spec.choose
    (twoFibreProductComm.{u, u + 1} q₀ q₀) (universal_compat p h') hK
    (dmEtaleDiagonalStructureMap_isLocallySurjective Ydm q₀ hq hD) t₀ γ₀ AΔ B S₀ hS₀ hS₀' P₀ r₀ h₀ f
  obtain ⟨x, κ, hκ⟩ := exists_squareZeroLift_of_point i p g h' γ P r e
  refine ⟨x, ?_⟩
  obtain ⟨⟨m₁, c₁⟩, ⟨m₂, c₂⟩⟩ := liftPairSquare_points i p g h' γ y₀ x _ _ rfl HEq.rfl
  have hm := hf _ (h _ _ (m₁ ≪≫ κ₀) (restriction_trans _ _ _ m₁ κ₀ _ _ hκ₀ c₁)
    (m₂ ≪≫ κ) (restriction_trans _ _ _ m₂ κ _ _ hκ c₂))
  have hadd := squareZeroLiftPair_cotangentMap_add hX hS i hi p hp g h' γ hD AΔ B y y₀ x
    (cotangentKernelInQuotientRing.{u + 1} StrI) π
  rw [hm, add_sub_cancel] at hadd
  exact hadd.symm

end HodgeAtoms.Stack
