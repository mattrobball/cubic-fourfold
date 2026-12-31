module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroLiftCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroFibreComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedPoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftPoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedLiftReduction_existsUnique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.two_fibre_product_universal_comm_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom

/-!
# Lifts of a square from points of the base change

A point of `X ×_S T'` over `T'` which restricts to the given point over `T` and lies over the
identity of `T'` gives a lift of the square.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Fibre" X:max T:max => (StackInGroupoids.toSchPseudofunctor X).obj (.mk (op T))

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor

set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor

set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor

set_option quotPrecheck false in
local notation "TestPoint" g:max T:max => (component g T).obj (ULift.up (Discrete.mk (𝟙 T)))

/-- The calculation in the fibre of the base: pasting the squares for a restricted point, for the
comparison with the test point and for the change of the base coordinate. -/
private theorem paste_eq {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    (P : A ⥤ D) (H : B ⥤ D) (R : C ⥤ D) {a₀ a₁ a₂ : A} (r₁ : a₀ ⟶ a₁) (a : a₁ ⟶ a₂)
    {b₀ b₁ b₂ b₃ : B} (r₂ : b₀ ⟶ b₁) (b : b₁ ⟶ b₂) (e : b₂ ⟶ b₃) (s : b₀ ⟶ b₃)
    {c₀ c₁ c₂ : C} (u : c₀ ⟶ c₁) (v : c₁ ⟶ c₂) (k₀ : P.obj a₀ ⟶ H.obj b₀)
    (k₁ : P.obj a₁ ⟶ H.obj b₁) (k₂ : P.obj a₂ ⟶ H.obj b₂) (n₁ : P.obj a₀ ⟶ R.obj c₀)
    (n₂ : H.obj b₀ ≅ R.obj c₁) (n₃ : H.obj b₃ ⟶ R.obj c₂)
    (h₀ : k₀ = n₁ ≫ R.map u ≫ n₂.inv) (h₁ : P.map r₁ ≫ k₁ = k₀ ≫ H.map r₂)
    (h₂ : P.map a ≫ k₂ = k₁ ≫ H.map b) (h₃ : r₂ ≫ b ≫ e = s)
    (h₄ : H.map s ≫ n₃ = n₂.hom ≫ R.map v) :
    P.map (r₁ ≫ a) ≫ k₂ ≫ H.map e ≫ n₃ = n₁ ≫ R.map (u ≫ v) := by
  calc P.map (r₁ ≫ a) ≫ k₂ ≫ H.map e ≫ n₃
      = P.map r₁ ≫ (P.map a ≫ k₂) ≫ H.map e ≫ n₃ := by simp only [Functor.map_comp, Category.assoc]
    _ = (P.map r₁ ≫ k₁) ≫ H.map b ≫ H.map e ≫ n₃ := by rw [h₂]; simp only [Category.assoc]
    _ = k₀ ≫ H.map s ≫ n₃ := by rw [h₁, ← h₃]; simp only [Functor.map_comp, Category.assoc]
    _ = n₁ ≫ R.map (u ≫ v) := by
        rw [h₄, h₀]; simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A point of the base change over `T'` which restricts to the given point over `T` and lies over the identity
of `T'` is the point of a lift of the square, compatibly with the restrictions to `T`. -/
theorem exists_squareZeroLift_of_point
    {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h') (y : Fibre (twoFibreProductStack p h') T')
    (r : (restrict (twoFibreProductStack p h') i).obj y ≅
      TestPoint (squareZeroBaseChangedPoint i p g h' γ).1 T)
    (e : (component (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h') T').obj y ≅
      (ULift.up (Discrete.mk (𝟙 T')) : Fibre (schemeStack T') T')) :
    ∃ (x : squareZeroLiftCategory i p (TestPoint g T) (TestPoint h' T')
        (squareZeroFibreComparison i p g h' γ))
      (κ : squareZeroBaseChangedLiftPoint i p g h' γ x ≅ y),
      (restrict (twoFibreProductStack p h') i).map κ.hom ≫ r.hom =
        (squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x).exists.choose.hom := by
  let t := squareZeroBaseChangedPoint i p g h' γ
  let idT : Fibre (schemeStack T) T := ULift.up (Discrete.mk (𝟙 T))
  let idT' : Fibre (schemeStack T') T' := ULift.up (Discrete.mk (𝟙 T'))
  let y' : CategoricalPullback (component p T') (component h' T') := y
  let e' : y'.snd ≅ idT' := e
  let tT : CategoricalPullback (component p T) (component h' T) := TestPoint t.1 T
  let r' : (show CategoricalPullback (component p T) (component h' T) from
    (restrict (twoFibreProductStack p h') i).obj y) ≅ tT := r
  let α := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp t.2.1 ⟨op T⟩)).app idT
  let β := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp t.2.2 ⟨op T⟩)).app idT
  let ebase : (component (schemeStackMap i) T).obj idT ≅ (restrict (schemeStack T') i).obj idT' :=
    eqToIso (congrArg (fun f : T ⟶ T' => ULift.up (Discrete.mk f))
      ((Category.id_comp i).trans (Category.comp_id i).symm))
  have hcomm : (component p T).map α.hom ≫ (γ.hom.as.app ⟨op T⟩).toNatTrans.app idT =
      tT.iso.hom ≫ (component h' T).map β.hom := by
    have h := twoFibreProduct_universal_comm_app p h' (Rep T) γ
      t.1 t.2.1 t.2.2 (squareZeroBaseChangedPoint_comm i p g h' γ) ⟨op T⟩ idT
    have hα : α.hom = (t.2.1.hom.as.app ⟨op T⟩).toNatTrans.app idT := by simp [α]
    have hβ : β.hom = (t.2.2.hom.as.app ⟨op T⟩).toNatTrans.app idT := by simp [β]
    rw [hα, hβ]
    exact h
  have hy := twoFibreProduct_map_obj_iso_hom.{u, u + 1, u, u + 1} p h' i.op y
  let a : (restrict X i).obj y'.fst ≅ TestPoint g T :=
    (CategoricalPullback.π₁ _ _).mapIso r' ≪≫ α
  let b : (component p T').obj y'.fst ≅ TestPoint h' T' := y'.iso ≪≫ (component h' T').mapIso e'
  have w : (component p T).map a.hom ≫ (squareZeroFibreComparison i p g h' γ).hom =
      ((squareZeroLiftComparisonSquare i p).iso.app y'.fst).hom ≫ (restrict S i).map b.hom := by
    have hd : (squareZeroFibreComparison i p g h' γ).hom =
        (γ.hom.as.app ⟨op T⟩).toNatTrans.app idT ≫ (component h' T).map ebase.hom ≫
          ((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app idT').hom := by
      have hγ : ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp γ ⟨op T⟩)).app idT).hom =
          (γ.hom.as.app ⟨op T⟩).toNatTrans.app idT := by
        simp only [Iso.app_hom, Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rw [← hγ]
      rfl
    refine (congrArg ((component p T).map a.hom ≫ ·) hd).trans ?_
    exact paste_eq (component p T) (component h' T) (restrict S i) r'.hom.fst α.hom r'.hom.snd
      β.hom ebase.hom ((restrict (schemeStack T') i).map e'.hom) y'.iso.hom
      ((component h' T').map e'.hom) _ tT.iso.hom _ _
      ((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).app y'.snd) _ hy r'.hom.w hcomm
      Discrete.hom_eq ((Cat.Hom.toNatIso (h'.naturality i.op.toLoc)).hom.naturality e'.hom)
  let x : squareZeroLiftCategory i p (TestPoint g T) (TestPoint h' T')
      (squareZeroFibreComparison i p g h' γ) :=
    ⟨y'.fst, Discrete.mk PUnit.unit, CategoricalPullback.mkIso a b w⟩
  let κ : squareZeroBaseChangedLiftPoint i p g h' γ x ≅ y :=
    (CategoricalPullback.mkIso (Iso.refl y'.fst) e'.symm (by
      change (component p T').map (𝟙 y'.fst) ≫ y'.iso.hom =
        (y'.iso.hom ≫ (component h' T').map e'.hom) ≫ (component h' T').map e'.inv
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, ← Functor.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]) :
      (⟨y'.fst, idT', b⟩ : CategoricalPullback (component p T') (component h' T')) ≅ y')
  refine ⟨x, κ, ?_⟩
  have hred := squareZeroBaseChangedLiftReduction_existsUnique i p g h' γ x
  have hκ : (component (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h') T).map
      ((restrict (twoFibreProductStack p h') i).map κ.hom) = 𝟙 _ :=
    (restrict X i).map_id y'.fst
  have hcand : (component (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h') T).map
      ((restrict (twoFibreProductStack p h') i).mapIso κ ≪≫ r).hom ≫ α.hom = a.hom := by
    refine (congrArg (· ≫ α.hom) (((component (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p h')
      T).map_comp _ _).trans ((congrArg (· ≫ _) hκ).trans (Category.id_comp _)))).trans ?_
    rfl
  exact congrArg Iso.hom (hred.unique hcand hred.exists.choose_spec)

/-- A point `y` of `X ×_S T'` over `T'` whose restriction to `T` is the point given by the square and
whose second coordinate is isomorphic to the identity of `T'` gives a lift of the square. -/
@[blueprint "square_zero_lift_of_base_change_point"]
theorem squareZeroLift_nonempty_of_point
    {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}} (i : T ⟶ T')
    (p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h') (y : Fibre (twoFibreProductStack p h') T')
    (r : (restrict (twoFibreProductStack p h') i).obj y ≅
      TestPoint (squareZeroBaseChangedPoint i p g h' γ).1 T)
    (e : (component (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h') T').obj y ≅
      (ULift.up (Discrete.mk (𝟙 T')) : Fibre (schemeStack T') T')) :
    Nonempty (squareZeroLiftCategory i p (TestPoint g T) (TestPoint h' T')
      (squareZeroFibreComparison i p g h' γ)) := by
  obtain ⟨x, -⟩ := exists_squareZeroLift_of_point i p g h' γ y r e
  exact ⟨x⟩

end HodgeAtoms.Stack
