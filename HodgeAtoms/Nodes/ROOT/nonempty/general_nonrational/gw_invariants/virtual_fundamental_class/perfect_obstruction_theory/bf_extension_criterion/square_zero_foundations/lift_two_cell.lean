module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison.api
import TauCeti.AlgebraicGeometry.Stack.Yoneda

/-!
# The 2-cell of a point which extends to a thickening

A point `t` of a stack `W` over `T` whose value extends to an object over `T'` factors through
`i : T ⟶ T'` up to a 2-cell. For a square `t ≫ δ ≅ i ≫ s` and a retraction `a` of `δ`, this 2-cell is the
one given by the square, whenever that holds on the universal points.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry Opposite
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
set_option quotPrecheck false in
local notation "TestPoint" g:max T:max =>
  (component g T).obj (ULift.up (Discrete.mk (𝟙 T)))

/-- Cancelling an isomorphism in a composite. -/
private theorem comp_inv_comp_of_eq {𝒞 : Type*} [Category 𝒞] {x y z v v' v'' : 𝒞} (p : x ⟶ y)
    (n : y ⟶ z) (q : z ⟶ v) (r : v ≅ v') (e : v ⟶ v'') (w : x ⟶ v')
    (h : w = p ≫ n ≫ q ≫ r.hom) : w ≫ r.inv ≫ e = p ≫ n ≫ q ≫ e := by
  rw [h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- A 2-cell chosen by its value on the universal point has that value. -/
private theorem preimageIso_hom_app {W : StackInGroupoids.{u}} {T : Scheme.{u}}
    {f g : Rep T ⟶ W.toSchPseudofunctor} (B : TestPoint f T ≅ TestPoint g T) :
    ((((StackInGroupoids.yonedaEquiv T W).functor.preimageIso (X := f) (Y := g) B).hom.as.app
      ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 T)))) = B.hom := by
  have h2 := (Pseudofunctor.yonedaEvaluation_map (F := W.toSchPseudofunctor) (X := T)
    ((StackInGroupoids.yonedaEquiv T W).functor.preimageIso (X := f) (Y := g) B).hom).symm
  exact h2.trans ((StackInGroupoids.yonedaEquiv T W).functor.map_preimage B.hom)

/-- The value of a composite 2-cell at an object is the composite of the values. -/
private theorem comp_as_app_app {X Y : StackInGroupoids.{u}} {T : Scheme.{u}}
    {f g h : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} (α : f ⟶ g) (β : g ⟶ h) (x : Fibre X T) :
    ((α ≫ β).as.app ⟨op T⟩).toNatTrans.app x =
      (α.as.app ⟨op T⟩).toNatTrans.app x ≫ (β.as.app ⟨op T⟩).toNatTrans.app x := by
  rw [Pseudofunctor.StrongTrans.homCategory_comp_as_app]
  rfl

/-- The value of an invertible 2-cell at an object. -/
private theorem isoApp_hom_app_app {X Y : StackInGroupoids.{u}} {T : Scheme.{u}}
    {f g : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} (α : f ≅ g) (x : Fibre X T) :
    ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨op T⟩)).app x).hom =
      (α.hom.as.app ⟨op T⟩).toNatTrans.app x := by
  rw [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]

/-- The fibre comparison of a square, as a composite of three morphisms. -/
private theorem squareZeroFibreComparison_hom {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}}
    (i : T ⟶ T') (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h) :
    (squareZeroFibreComparison i p g h γ).hom =
      (γ.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 T))) ≫
        (component h T).map (eqToIso (C := Fibre (schemeStack T') T)
            (congrArg (fun f : T ⟶ T' => ULift.up (Discrete.mk f))
              ((Category.id_comp i).trans (Category.comp_id i).symm))).hom ≫
          (h.naturality i.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 T'))) := by
  exact congrArg (· ≫ (component h T).map (eqToIso (C := Fibre (schemeStack T') T)
      (congrArg (fun f : T ⟶ T' => ULift.up (Discrete.mk f))
        ((Category.id_comp i).trans (Category.comp_id i).symm))).hom ≫
          (h.naturality i.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 T'))))
    (isoApp_hom_app_app γ (ULift.up (Discrete.mk (𝟙 T)) : Fibre (schemeStack T) T))

/-- The property of `exists_liftCell`, for every morphism `M` and 2-cell `ρ` whose value on the universal
point of `T` is the given identification with the object `P`. -/
private theorem liftCell_of_value {W : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (t : Rep T ⟶ W.toSchPseudofunctor) (P : Fibre W T')
    (r : (restrict W i).obj P ≅ TestPoint t T) (M : Rep T' ⟶ W.toSchPseudofunctor)
    (ρ : t ≅ schemeStackMap i ≫ M) (eM : TestPoint M T' ≅ P)
    (hb : (ρ.hom.as.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 T))) ≫
        (component M T).map (eqToIso (C := Fibre (schemeStack T') T)
            (congrArg (fun f : T ⟶ T' => ULift.up (Discrete.mk f))
              ((Category.id_comp i).trans (Category.comp_id i).symm))).hom ≫
          (M.naturality i.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 T'))) =
      r.inv ≫ (restrict W i).map eM.inv) :
      ∀ {D : StackInGroupoids.{u}} (δ : W.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
        (a : D.toSchPseudofunctor ⟶ W.toSchPseudofunctor) (w : δ ≫ a ≅ 𝟙 W.toSchPseudofunctor)
        (s : Rep T' ⟶ D.toSchPseudofunctor) (θ : t ≫ δ ≅ schemeStackMap i ≫ s)
        (m₀ : (component a T').obj (TestPoint s T') ≅ P),
        (component a T).map (squareZeroFibreComparison i δ t s θ).hom ≫
            (a.naturality i.op.toLoc).hom.toNatTrans.app (TestPoint s T') ≫
              (restrict W i).map m₀.hom ≫ r.hom =
          (w.hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t T) →
        ∃ m : s ≫ a ≅ M,
          Pseudofunctor.StrongTrans.associator t δ a ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t w ≪≫
                Pseudofunctor.StrongTrans.rightUnitor t ≪≫ ρ =
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ a ≪≫
              Pseudofunctor.StrongTrans.associator (schemeStackMap i) s a ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap i) m := by
  let idT : Fibre (schemeStack T) T := ULift.up (Discrete.mk (𝟙 T))
  let idT' : Fibre (schemeStack T') T' := ULift.up (Discrete.mk (𝟙 T'))
  let eci : (component (schemeStackMap i) T).obj idT ≅ (restrict (schemeStack T') i).obj idT' :=
    eqToIso (congrArg (fun f : T ⟶ T' => ULift.up (Discrete.mk f))
      ((Category.id_comp i).trans (Category.comp_id i).symm))
  let τ : TestPoint (schemeStackMap i ≫ M) T ≅ (restrict W i).obj (TestPoint M T') :=
    (component M T).mapIso eci ≪≫ (Cat.Hom.toNatIso (M.naturality i.op.toLoc)).app idT'
  intro D δ a w s θ m₀ hc
  let m : s ≫ a ≅ M := (StackInGroupoids.yonedaEquiv T' W).functor.preimageIso (m₀ ≪≫ eM.symm)
  have hm : (m.hom.as.app ⟨op T'⟩).toNatTrans.app idT' = (m₀ ≪≫ eM.symm).hom :=
    preimageIso_hom_app (f := s ≫ a) (g := M) (m₀ ≪≫ eM.symm)
  refine ⟨m, ?_⟩
  refine ((squareZeroFibreComparison_whiskerLeft i a (t ≫ δ)
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ a ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap i) s a) m _).mpr ?_).trans
        (Iso.trans_assoc _ _ _)
  apply Iso.ext
  have hθ : (squareZeroFibreComparison i δ t s θ).hom =
      (θ.hom.as.app ⟨op T⟩).toNatTrans.app idT ≫ (component s T).map eci.hom ≫
        (s.naturality i.op.toLoc).hom.toNatTrans.app idT' := squareZeroFibreComparison_hom i δ t s θ
  have hcmp : ∀ (h : Rep T' ⟶ W.toSchPseudofunctor) (γ : (t ≫ δ) ≫ a ≅ schemeStackMap i ≫ h),
      (squareZeroFibreComparison i a (t ≫ δ) h γ).hom =
        (γ.hom.as.app ⟨op T⟩).toNatTrans.app idT ≫ (component h T).map eci.hom ≫
          (h.naturality i.op.toLoc).hom.toNatTrans.app idT' :=
    fun h γ => squareZeroFibreComparison_hom i a (t ≫ δ) h γ
  have hτ : τ.hom = (component M T).map eci.hom ≫
      (M.naturality i.op.toLoc).hom.toNatTrans.app idT' := by rfl
  have hl : ((Pseudofunctor.StrongTrans.associator t δ a ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t w ≪≫
        Pseudofunctor.StrongTrans.rightUnitor t ≪≫ ρ).hom.as.app ⟨op T⟩).toNatTrans.app idT =
      (w.hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t T) ≫
        (ρ.hom.as.app ⟨op T⟩).toNatTrans.app idT := by
    simp only [Iso.trans_hom]
    refine (comp_as_app_app _ _ _).trans ((congrArg (_ ≫ ·) ((comp_as_app_app _ _ _).trans
      (congrArg (_ ≫ ·) (comp_as_app_app _ _ _)))).trans ?_)
    change 𝟙 _ ≫ (w.hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t T) ≫ 𝟙 _ ≫ _ = _
    exact (Category.id_comp _).trans (congrArg (_ ≫ ·) (Category.id_comp _))
  have hr : ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ a ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap i) s a).hom.as.app
        ⟨op T⟩).toNatTrans.app idT =
      (component a T).map ((θ.hom.as.app ⟨op T⟩).toNatTrans.app idT) := by
    simp only [Iso.trans_hom]
    refine (comp_as_app_app _ _ _).trans ?_
    change (component a T).map ((θ.hom.as.app ⟨op T⟩).toNatTrans.app idT) ≫ 𝟙 _ = _
    rw [Category.comp_id]
  have hn : ((s ≫ a).naturality i.op.toLoc).hom.toNatTrans.app idT' =
      (component a T).map ((s.naturality i.op.toLoc).hom.toNatTrans.app idT') ≫
        (a.naturality i.op.toLoc).hom.toNatTrans.app (TestPoint s T') := by
    change 𝟙 _ ≫ (component a T).map ((s.naturality i.op.toLoc).hom.toNatTrans.app idT') ≫ 𝟙 _ ≫
      (a.naturality i.op.toLoc).hom.toNatTrans.app (TestPoint s T') ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have hmi : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp m ⟨op T'⟩)).app idT').hom =
      (m₀ ≪≫ eM.symm).hom := (isoApp_hom_app_app m idT').trans hm
  have hw : (w.hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t T) ≫
        (ρ.hom.as.app ⟨op T⟩).toNatTrans.app idT ≫ τ.hom =
      (component a T).map (squareZeroFibreComparison i δ t s θ).hom ≫
        (a.naturality i.op.toLoc).hom.toNatTrans.app (TestPoint s T') ≫
          (restrict W i).map (m₀.hom ≫ eM.inv) :=
    (congrArg ((w.hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t T) ≫ ·) hb).trans
      ((comp_inv_comp_of_eq _ _ _ r _ _ hc.symm).trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
        ((restrict W i).map_comp _ _).symm)))
  rw [Iso.trans_hom, Functor.mapIso_hom, hmi, hcmp, hcmp, hl, hr, hn]
  refine (Category.assoc _ _ _).trans (hw.trans ?_)
  rw [hθ]
  refine (congrArg (· ≫ _) (((component a T).map_comp _ _).trans
    (congrArg (_ ≫ ·) ((component a T).map_comp _ _)))).trans ?_
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans
    (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _))))).symm)


set_option hygiene false in
set_option quotPrecheck false in
/-- The value of a 2-cell `ρ : t ≅ i ≫ M` at the universal point of `T`, as a morphism to the restriction of
the value of `M` at the universal point of `T'`. -/
local notation "CellValue[" i "," M "," ρ ";" T "," T' "]" =>
  ((Pseudofunctor.StrongTrans.Modification.app (Pseudofunctor.StrongTrans.Hom.as (Iso.hom ρ)) ⟨op T⟩).toNatTrans.app
      (ULift.up (Discrete.mk (𝟙 T))) ≫
    (component M T).map (eqToIso (C := Fibre (schemeStack T') T)
      (congrArg (fun f : T ⟶ T' => ULift.up (Discrete.mk f))
        ((Category.id_comp i).trans (Category.comp_id i).symm))).hom ≫
      (Pseudofunctor.StrongTrans.naturality M (Quiver.Hom.op i).toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk (𝟙 T'))))

/-- The factorization of `exists_liftCell`, together with the identification of the value of `M` with `P` and
the value of `ρ`. -/
theorem exists_liftCell_point {W : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (t : Rep T ⟶ W.toSchPseudofunctor) (P : Fibre W T')
    (r : (restrict W i).obj P ≅ TestPoint t T) :
    ∃ (M : Rep T' ⟶ W.toSchPseudofunctor) (ρ : t ≅ schemeStackMap i ≫ M) (eM : TestPoint M T' ≅ P),
      CellValue[i, M, ρ; T, T'] = r.inv ≫ (restrict W i).map eM.inv ∧
      ∀ {D : StackInGroupoids.{u}} (δ : W.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
        (a : D.toSchPseudofunctor ⟶ W.toSchPseudofunctor) (w : δ ≫ a ≅ 𝟙 W.toSchPseudofunctor)
        (s : Rep T' ⟶ D.toSchPseudofunctor) (θ : t ≫ δ ≅ schemeStackMap i ≫ s)
        (m₀ : (component a T').obj (TestPoint s T') ≅ P),
        (component a T).map (squareZeroFibreComparison i δ t s θ).hom ≫
            (a.naturality i.op.toLoc).hom.toNatTrans.app (TestPoint s T') ≫
              (restrict W i).map m₀.hom ≫ r.hom =
          (w.hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t T) →
        ∃ m : s ≫ a ≅ M,
          Pseudofunctor.StrongTrans.associator t δ a ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t w ≪≫
                Pseudofunctor.StrongTrans.rightUnitor t ≪≫ ρ =
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ a ≪≫
              Pseudofunctor.StrongTrans.associator (schemeStackMap i) s a ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap i) m := by
  let M : Rep T' ⟶ W.toSchPseudofunctor := (StackInGroupoids.yonedaEquiv T' W).inverse.obj P
  let eM : TestPoint M T' ≅ P := (StackInGroupoids.yonedaEquiv T' W).counitIso.app P
  let idT : Fibre (schemeStack T) T := ULift.up (Discrete.mk (𝟙 T))
  let idT' : Fibre (schemeStack T') T' := ULift.up (Discrete.mk (𝟙 T'))
  let eci : (component (schemeStackMap i) T).obj idT ≅ (restrict (schemeStack T') i).obj idT' :=
    eqToIso (congrArg (fun f : T ⟶ T' => ULift.up (Discrete.mk f))
      ((Category.id_comp i).trans (Category.comp_id i).symm))
  let τ : TestPoint (schemeStackMap i ≫ M) T ≅ (restrict W i).obj (TestPoint M T') :=
    (component M T).mapIso eci ≪≫ (Cat.Hom.toNatIso (M.naturality i.op.toLoc)).app idT'
  let b : TestPoint t T ≅ TestPoint (schemeStackMap i ≫ M) T :=
    (r.symm ≪≫ ((restrict W i).mapIso eM).symm) ≪≫ τ.symm
  let ρ : t ≅ schemeStackMap i ≫ M := (StackInGroupoids.yonedaEquiv T W).functor.preimageIso b
  have hρ : (ρ.hom.as.app ⟨op T⟩).toNatTrans.app idT = b.hom := preimageIso_hom_app b
  have hb : b.hom ≫ τ.hom = r.inv ≫ (restrict W i).map eM.inv :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) τ.inv_hom_id).trans (Category.comp_id _))
  have hv := (congrArg (· ≫ τ.hom) hρ).trans hb
  exact ⟨M, ρ, eM, hv, liftCell_of_value i t P r M ρ eM hv⟩

/-- Let the value of `t` at the universal point of `T` be identified by `r` with the restriction of an
object `P` over `T'`. Then `t` factors through `i` by a morphism `M` and a 2-cell `ρ`, such that for
every square `θ` from `i` to `δ` and every retraction `a` of `δ` whose value on the square is `P`,
compatibly with `r`, the cell `ρ` is the composite of `θ` with `a`. -/
@[blueprint "square_zero_lift_two_cell"]
theorem exists_liftCell {W : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (t : Rep T ⟶ W.toSchPseudofunctor) (P : Fibre W T')
    (r : (restrict W i).obj P ≅ TestPoint t T) :
    ∃ (M : Rep T' ⟶ W.toSchPseudofunctor) (ρ : t ≅ schemeStackMap i ≫ M),
      ∀ {D : StackInGroupoids.{u}} (δ : W.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
        (a : D.toSchPseudofunctor ⟶ W.toSchPseudofunctor) (w : δ ≫ a ≅ 𝟙 W.toSchPseudofunctor)
        (s : Rep T' ⟶ D.toSchPseudofunctor) (θ : t ≫ δ ≅ schemeStackMap i ≫ s)
        (m₀ : (component a T').obj (TestPoint s T') ≅ P),
        (component a T).map (squareZeroFibreComparison i δ t s θ).hom ≫
            (a.naturality i.op.toLoc).hom.toNatTrans.app (TestPoint s T') ≫
              (restrict W i).map m₀.hom ≫ r.hom =
          (w.hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t T) →
        ∃ m : s ≫ a ≅ M,
          Pseudofunctor.StrongTrans.associator t δ a ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t w ≪≫
                Pseudofunctor.StrongTrans.rightUnitor t ≪≫ ρ =
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ a ≪≫
              Pseudofunctor.StrongTrans.associator (schemeStackMap i) s a ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap i) m := by
  obtain ⟨M, ρ, -, -, h⟩ := exists_liftCell_point i t P r
  exact ⟨M, ρ, h⟩

/-- Every morphism `M` from `T'` with a 2-cell `ρ : t ≅ i ≫ M` is the one of `exists_liftCell` for the
value of `M` on the universal point of `T'` and an identification of its restriction with the value of `t`. -/
theorem exists_liftPoint_of_cell {W : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (t : Rep T ⟶ W.toSchPseudofunctor) (M : Rep T' ⟶ W.toSchPseudofunctor)
    (ρ : t ≅ schemeStackMap i ≫ M) :
    ∃ r : (restrict W i).obj (TestPoint M T') ≅ TestPoint t T,
      ∀ {D : StackInGroupoids.{u}} (δ : W.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
        (a : D.toSchPseudofunctor ⟶ W.toSchPseudofunctor) (w : δ ≫ a ≅ 𝟙 W.toSchPseudofunctor)
        (s : Rep T' ⟶ D.toSchPseudofunctor) (θ : t ≫ δ ≅ schemeStackMap i ≫ s)
        (m₀ : (component a T').obj (TestPoint s T') ≅ TestPoint M T'),
        (component a T).map (squareZeroFibreComparison i δ t s θ).hom ≫
            (a.naturality i.op.toLoc).hom.toNatTrans.app (TestPoint s T') ≫
              (restrict W i).map m₀.hom ≫ r.hom =
          (w.hom.as.app ⟨op T⟩).toNatTrans.app (TestPoint t T) →
        ∃ m : s ≫ a ≅ M,
          Pseudofunctor.StrongTrans.associator t δ a ≪≫
              Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t w ≪≫
                Pseudofunctor.StrongTrans.rightUnitor t ≪≫ ρ =
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) θ a ≪≫
              Pseudofunctor.StrongTrans.associator (schemeStackMap i) s a ≪≫
                Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap i) m := by
  let idT : Fibre (schemeStack T) T := ULift.up (Discrete.mk (𝟙 T))
  let idT' : Fibre (schemeStack T') T' := ULift.up (Discrete.mk (𝟙 T'))
  let eci : (component (schemeStackMap i) T).obj idT ≅ (restrict (schemeStack T') i).obj idT' :=
    eqToIso (congrArg (fun f : T ⟶ T' => ULift.up (Discrete.mk f))
      ((Category.id_comp i).trans (Category.comp_id i).symm))
  let τ : TestPoint (schemeStackMap i ≫ M) T ≅ (restrict W i).obj (TestPoint M T') :=
    (component M T).mapIso eci ≪≫ (Cat.Hom.toNatIso (M.naturality i.op.toLoc)).app idT'
  let v : TestPoint t T ≅ TestPoint (schemeStackMap i ≫ M) T :=
    (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ρ ⟨op T⟩)).app idT
  have hv : v.hom = (ρ.hom.as.app ⟨op T⟩).toNatTrans.app idT := isoApp_hom_app_app ρ idT
  refine ⟨(v ≪≫ τ).symm, liftCell_of_value i t (TestPoint M T') (v ≪≫ τ).symm M ρ (Iso.refl _) ?_⟩
  have h₁ : (restrict W i).map (Iso.refl (TestPoint M T')).inv = 𝟙 _ := (restrict W i).map_id _
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h₁).symm
  exact (congrArg (· ≫ τ.hom) hv.symm).trans (Category.comp_id (v.hom ≫ τ.hom)).symm

/-- Rearrangement of the values in `exists_liftCell_comp`. -/
private theorem liftCell_value_rearrange {𝒞 : Type*} [Category 𝒞]
    {x₀ x₁ x₂ x₃ x₄ y₁ y₂ z₁ z₂ z₃ z₄ : 𝒞}
    (rj : x₀ ⟶ x₁) (ej : x₁ ⟶ x₂) (n₂ : x₂ ⟶ x₃) (n₁ : x₁ ⟶ y₁) (e₁ : y₁ ⟶ x₃) (e₁' : x₃ ⟶ y₁)
    (l : y₁ ⟶ y₂) (ei : y₂ ⟶ z₁) (pb : z₁ ⟶ x₄) (Θ : x₀ ⟶ z₂) (pa : z₂ ⟶ z₃) (ri : z₃ ⟶ z₄)
    (q : z₄ ⟶ y₂) (h₁ : ej ≫ n₂ = n₁ ≫ e₁) (h₂ : e₁ ≫ e₁' = 𝟙 _)
    (K : rj ≫ n₁ ≫ l = Θ ≫ pa ≫ ri ≫ q) :
    ((rj ≫ ej) ≫ n₂) ≫ e₁' ≫ l ≫ ei ≫ pb = Θ ≫ pa ≫ ri ≫ q ≫ ei ≫ pb := by
  calc ((rj ≫ ej) ≫ n₂) ≫ e₁' ≫ l ≫ ei ≫ pb
      = rj ≫ (ej ≫ n₂) ≫ e₁' ≫ l ≫ ei ≫ pb := by simp only [Category.assoc]
    _ = (rj ≫ n₁ ≫ l) ≫ ei ≫ pb := by
      rw [h₁]; simp only [Category.assoc, reassoc_of% h₂]
    _ = _ := by rw [K]; simp only [Category.assoc]

/-- **Comparison of two factorizations from the values of the lifts.** Let `(Mj, ρj)` factor `tj` through `j`
with value `Pj`, and `(Mi, ρi)` factor `ti` through `i` with value `Pi`. Let `m` be a morphism and `Θ` a
2-cell from `tj ≫ m` to a morphism `A`, whose value is that of `ti` restricted along `a`. An isomorphism `l` from `m Pj` to the restriction of `Pi` along `b`,
compatible with the identifications over `U`, gives a 2-cell from `Mj ≫ m` to `N`, compatible with
`ρj`, `Θ` and `Γ`. Here `N` has the value of `Mi` restricted along `b`, and `Γ` that of `ρi`. -/
theorem exists_liftCell_comp {V W : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}}
    (i : T ⟶ T') (j : U ⟶ U') (a : U ⟶ T) (b : U' ⟶ T')
    (m : V.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
    (tj : Rep U ⟶ V.toSchPseudofunctor) (ti : Rep T ⟶ W.toSchPseudofunctor)
    (A : Rep U ⟶ W.toSchPseudofunctor) (Θ : tj ≫ m ≅ A)
    (Mj : Rep U' ⟶ V.toSchPseudofunctor) (ρj : tj ≅ schemeStackMap j ≫ Mj)
    (Pj : Fibre V U') (rj : (restrict V j).obj Pj ≅ TestPoint tj U) (ej : TestPoint Mj U' ≅ Pj)
    (hj : CellValue[j, Mj, ρj; U, U'] = rj.inv ≫ (restrict V j).map ej.inv)
    (Mi : Rep T' ⟶ W.toSchPseudofunctor) (ρi : ti ≅ schemeStackMap i ≫ Mi)
    (Pi : Fibre W T') (ri : (restrict W i).obj Pi ≅ TestPoint ti T) (ei : TestPoint Mi T' ≅ Pi)
    (hi : CellValue[i, Mi, ρi; T, T'] = ri.inv ≫ (restrict W i).map ei.inv)
    (Q : restrict W i ⋙ restrict W a ≅ restrict W b ⋙ restrict W j)
    (pa : (restrict W a).obj (TestPoint ti T) ≅ TestPoint A U)
    (N : Rep U' ⟶ W.toSchPseudofunctor)
    (pb : (restrict W b).obj (TestPoint Mi T') ≅ TestPoint N U')
    (Γ : A ≅ schemeStackMap j ≫ N)
    (hΓ : CellValue[j, N, Γ; U, U'] =
      pa.inv ≫ (restrict W a).map CellValue[i, Mi, ρi; T, T'] ≫ Q.hom.app (TestPoint Mi T') ≫
        (restrict W j).map pb.hom)
    (l : (component m U').obj Pj ≅ (restrict W b).obj Pi)
    (K : (component m U).map rj.inv ≫ (m.naturality j.op.toLoc).hom.toNatTrans.app Pj ≫
          (restrict W j).map l.hom =
        (Θ.hom.as.app ⟨op U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 U))) ≫ pa.inv ≫
          (restrict W a).map ri.inv ≫ Q.hom.app Pi) :
    ∃ β : Mj ≫ m ≅ N,
      Θ ≪≫ Γ = (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ρj m ≪≫
        Pseudofunctor.StrongTrans.associator (schemeStackMap j) Mj m) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap j) β := by
  let idU : Fibre (schemeStack U) U := ULift.up (Discrete.mk (𝟙 U))
  let idU' : Fibre (schemeStack U') U' := ULift.up (Discrete.mk (𝟙 U'))
  let ecj : (component (schemeStackMap j) U).obj idU ≅ (restrict (schemeStack U') j).obj idU' :=
    eqToIso (congrArg (fun f : U ⟶ U' => ULift.up (Discrete.mk f))
      ((Category.id_comp j).trans (Category.comp_id j).symm))
  let L : TestPoint (Mj ≫ m) U' ≅ TestPoint N U' :=
    (component m U').mapIso ej ≪≫ l ≪≫ (restrict W b).mapIso ei.symm ≪≫ pb
  let β : Mj ≫ m ≅ N :=
    (StackInGroupoids.yonedaEquiv U' W).functor.preimageIso L
  have hβ : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β ⟨op U'⟩)).app idU').hom = L.hom :=
    (isoApp_hom_app_app β idU').trans (preimageIso_hom_app (f := Mj ≫ m) (g := N) L)
  refine ⟨β, (squareZeroFibreComparison_whiskerLeft j m tj _ β _).mpr (Iso.ext ?_)⟩
  rw [Iso.trans_hom, Functor.mapIso_hom, hβ, squareZeroFibreComparison_hom, squareZeroFibreComparison_hom]
  have hl : ((Θ ≪≫ Γ).hom.as.app ⟨op U⟩).toNatTrans.app idU =
      (Θ.hom.as.app ⟨op U⟩).toNatTrans.app idU ≫ (Γ.hom.as.app ⟨op U⟩).toNatTrans.app idU :=
    comp_as_app_app _ _ _
  have hr : ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ρj m ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap j) Mj m).hom.as.app ⟨op U⟩).toNatTrans.app idU =
      (component m U).map ((ρj.hom.as.app ⟨op U⟩).toNatTrans.app idU) := by
    simp only [Iso.trans_hom]
    refine (comp_as_app_app _ _ _).trans ?_
    change (component m U).map ((ρj.hom.as.app ⟨op U⟩).toNatTrans.app idU) ≫ 𝟙 _ = _
    rw [Category.comp_id]
  have hn : ((Mj ≫ m).naturality j.op.toLoc).hom.toNatTrans.app idU' =
      (component m U).map ((Mj.naturality j.op.toLoc).hom.toNatTrans.app idU') ≫
        (m.naturality j.op.toLoc).hom.toNatTrans.app (TestPoint Mj U') := by
    change 𝟙 _ ≫ (component m U).map ((Mj.naturality j.op.toLoc).hom.toNatTrans.app idU') ≫ 𝟙 _ ≫
      (m.naturality j.op.toLoc).hom.toNatTrans.app (TestPoint Mj U') ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have hleft : ((Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ρj m ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap j) Mj m).hom.as.app ⟨op U⟩).toNatTrans.app idU ≫
        (component (Mj ≫ m) U).map ecj.hom ≫
          ((Mj ≫ m).naturality j.op.toLoc).hom.toNatTrans.app idU' =
      ((component m U).map rj.inv ≫ (component m U).map ((restrict V j).map ej.inv)) ≫
        (m.naturality j.op.toLoc).hom.toNatTrans.app (TestPoint Mj U') := by
    rw [hr, hn]
    refine Eq.trans ?_ (congrArg (· ≫ (m.naturality j.op.toLoc).hom.toNatTrans.app (TestPoint Mj U'))
      ((congrArg (component m U).map hj).trans ((component m U).map_comp _ _)))
    refine Eq.trans ?_ (congrArg (· ≫ (m.naturality j.op.toLoc).hom.toNatTrans.app (TestPoint Mj U'))
      (((component m U).map_comp _ _).trans (congrArg (_ ≫ ·) ((component m U).map_comp _ _)))).symm
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  have hright : ((Θ ≪≫ Γ).hom.as.app ⟨op U⟩).toNatTrans.app idU ≫
        (component N U).map ecj.hom ≫
          (N.naturality j.op.toLoc).hom.toNatTrans.app idU' =
      (Θ.hom.as.app ⟨op U⟩).toNatTrans.app idU ≫ pa.inv ≫ (restrict W a).map ri.inv ≫
        Q.hom.app Pi ≫ (restrict W j).map ((restrict W b).map ei.inv) ≫ (restrict W j).map pb.hom := by
    rw [hl]
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hΓ.trans (congrArg (pa.inv ≫ ·) ?_)))
    refine (congrArg (· ≫ _) ((congrArg (restrict W a).map hi).trans ((restrict W a).map_comp _ _))).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    have hQ := Q.hom.naturality ei.inv
    exact (reassoc_of% hQ) ((restrict W j).map pb.hom)
  have hL : (restrict W j).map L.hom = (restrict W j).map ((component m U').map ej.hom) ≫
      (restrict W j).map l.hom ≫ (restrict W j).map ((restrict W b).map ei.inv) ≫
        (restrict W j).map pb.hom :=
    ((restrict W j).map_comp _ _).trans (congrArg (_ ≫ ·) (((restrict W j).map_comp _ _).trans
      (congrArg (_ ≫ ·) ((restrict W j).map_comp _ _))))
  refine hright.trans (Eq.trans ?_ (congrArg₂ (· ≫ ·) hleft hL).symm)
  refine (liftCell_value_rearrange _ _ _ _ ((restrict W j).map ((component m U').map ej.inv)) _ _ _ _ _ _ _ _
    ((m.naturality j.op.toLoc).hom.toNatTrans.naturality ej.inv) ?_ K).symm
  refine ((restrict W j).map_comp _ _).symm.trans ((congrArg (restrict W j).map
    (((component m U').map_comp _ _).symm.trans ((congrArg (component m U').map ej.inv_hom_id).trans
      ((component m U').map_id _)))).trans ((restrict W j).map_id _))

end HodgeAtoms.Stack
