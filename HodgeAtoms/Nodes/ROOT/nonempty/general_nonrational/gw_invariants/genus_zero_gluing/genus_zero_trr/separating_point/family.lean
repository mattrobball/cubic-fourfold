module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_family
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_vertical
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option backward.isDefEq.respectTransparency false

local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "Fam(" Y "," n ")" =>
  Pseudofunctor.CoGrothendieck (markedMapSlicePseudofunctor (SmoothProjectiveComplexVariety.structureMap Y) n)
/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x
set_option quotPrecheck false
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x

/-- The structure map of an object of the stack of stable maps is that of the base of its family. -/
theorem stableMap_str {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)} {T : Scheme.{0}}
    (m : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op T⟩) :
    eqToHom (stableMapFamily_base at(T,m)) ≫ M(Y,n,β).str m = ((stableMapFamily Y n β).obj at(T,m)).base.hom := by
  have := degreeStableMapProperty_isClosed Y n β
  have key (v : (totalProj (degreeStableMapProperty Y n β).fullsubcategory).Fiber T) :
      eqToHom v.2 ≫ M(Y,n,β).str v = v.1.base.hom := by
    obtain ⟨v, rfl⟩ := v
    exact Category.id_comp _
  exact key m

/-- **A family of stable maps is given by an object of the stack.** A family of stable maps of class `δ`, pulled back
along a map `b` to its base, is the family of an object of the stack of stable maps. -/
theorem exists_stableMap_of_family {Y : SmoothProjectiveComplexVariety} {n : ℕ} (P : Fam(Y,n)) (δ : H₂(Y))
    (h : (degreeStableMapProperty Y n δ).prop ⟨op P.base⟩ P.fiber) {T : Scheme.{0}} (b : T ⟶ P.base.left) :
    ∃ (m : M(Y,n,δ).X.toSchPseudofunctor.obj ⟨op T⟩) (u : (stableMapFamily Y n δ).obj at(T,m) ⟶ P),
      M(Y,n,δ).str m = b ≫ P.base.hom ∧ u.base.left = eqToHom (stableMapFamily_base at(T,m)) ≫ b := by
  have := degreeStableMapProperty_isClosed Y n δ
  let a : Over.mk (b ≫ P.base.hom) ⟶ P.base := Over.homMk b rfl
  let B := (markedMapPull Y.structureMap n a).obj P.fiber
  let ξ : (degreeStableMapProperty Y n δ).fullsubcategory.obj ⟨op (Over.mk (b ≫ P.base.hom))⟩ :=
    ⟨B, Pseudofunctor.ObjectProperty.IsClosedUnderMapObj.map_obj (P := degreeStableMapProperty Y n δ) h a.op.toLoc⟩
  let m : M(Y,n,δ).X.toSchPseudofunctor.obj ⟨op T⟩ :=
    (inclFibre (F := (degreeStableMapProperty Y n δ).fullsubcategory) T (b ≫ P.base.hom)).obj ξ
  let u : (⟨Over.mk (b ≫ P.base.hom), B⟩ : Fam(Y,n)) ⟶ P := ⟨a, 𝟙 B⟩
  refine ⟨m, u, ?_, (Category.id_comp _).symm⟩
  have s := stableMap_str m
  exact (Category.id_comp _).symm.trans s

/-- An arrow of the families of two objects over the same scheme that is the identity there comes from an arrow of the
objects. -/
theorem exists_stableMap_hom_of_family {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)} {T : Scheme.{0}}
    {m m' : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op T⟩}
    (φ : (stableMapFamily Y n β).obj at(T,m) ⟶ (stableMapFamily Y n β).obj at(T,m'))
    (h : ∃ q, φ.base.left = eqToHom q) :
    ∃ θ : m ≅ m', (stableMapFamily Y n β).map ((CoGrothendieck.ι _ T).map θ.hom) = φ := by
  have := (qrrStableMapFamilyFullyFaithful Y n β).1
  obtain ⟨φ', rfl⟩ := (stableMapFamily Y n β).map_surjective φ
  obtain ⟨q, hq⟩ := h
  obtain ⟨θ, rfl⟩ := exists_coGrothendieckIota_map_eq_of_base_eq_id _ φ'
    (stableMapFamily_map_base_eq_id_of_base_left_eqToHom Y n β T φ' hq)
  have := (M(Y,n,β).X.isGroupoid T).all_isIso θ
  exact ⟨asIso θ, rfl⟩

/-- The value of a stable map at a mark is that of any family it is a pull-back of. -/
theorem stableMap_value_of_family {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)} {T : Scheme.{0}}
    (m : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op T⟩) {P : Fam(Y,n)} (f : (stableMapFamily Y n β).obj at(T,m) ⟶ P)
    (b : T ⟶ P.base.left) (hb : f.base.left = eqToHom (stableMapFamily_base at(T,m)) ≫ b) (i : Fin n) :
    (stableMapCurveMark i at(T,m)).1 ≫ markedMapCurveMap f = b ≫ P.fiber.of.obj.curve.marking i ∧
    (stableMapCurveMark i at(T,m)).1 ≫ ((stableMapFamily Y n β).obj at(T,m)).fiber.of.obj.map ≫
        pullback.fst Y.structureMap ((stableMapFamily Y n β).obj at(T,m)).base.hom =
      b ≫ P.fiber.of.obj.curve.marking i ≫ P.fiber.of.obj.map ≫ pullback.fst Y.structureMap P.base.hom := by
  obtain ⟨-, c, d⟩ := markedMapCurveMap_cartesian f
  have e : (stableMapCurveMark i at(T,m)).1 ≫ markedMapCurveMap f = b ≫ P.fiber.of.obj.curve.marking i := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (c i)).trans ?_)
    rw [hb, Category.assoc, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  refine ⟨e, ?_⟩
  rw [← d, ← Category.assoc, e, Category.assoc]

end HodgeAtoms
