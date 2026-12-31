module

public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.api
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
public import Mathlib.CategoryTheory.Endomorphism

public section

open CategoryTheory Opposite
open scoped Bicategory

universe u v w z r

namespace HodgeAtoms

variable {C : Type u} [Category.{v} C] {G H : Cᵒᵖ ⥤ GrpCat.{r}}
  {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}

/-- Vertical endomorphisms of the included fibre come from that fibre. -/
theorem actionFiberInclusion_vertical (A : CoherentGroupPresheafAction G F) (U : C)
    (x : F.obj ⟨op U⟩) (f : End ((actionFiberInclusion A U).obj x))
    (hf : f.asHom.base = 𝟙 _) :
    ∃ g : End x, (actionFiberInclusion A U).mapEnd x g = f := by
  obtain ⟨act, h⟩ := A
  subst h
  obtain ⟨⟨b, m⟩⟩ := f
  change b = 𝟙 _ at hf
  subst b
  let q := G.singleObjSection.toFunctor.obj (op U)
  refine ⟨End.of ((act.mapId ⟨q⟩).inv.toNatTrans.app x ≫ m), End.ext ?_⟩
  let Q : Pseudofunctor.Grothendieck act := ⟨q, x⟩
  have he : (act.mapId ⟨q⟩).hom.toNatTrans.app x ≫
      ((act.mapId ⟨q⟩).inv.toNatTrans.app x ≫ m) = m :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ m) ((Cat.Hom.toNatIso (act.mapId ⟨q⟩)).hom_inv_id_app x)).trans
        (Category.id_comp _))
  exact (actionFiberInclusion_mk_map (G := G) act U
    ((act.mapId ⟨q⟩).inv.toNatTrans.app x ≫ m)).trans
      (congrArg (fun z => (⟨𝟙 q, z⟩ : Q ⟶ Q)) he)

/-- Evaluation of a restricted lift reads its value on the corresponding label. -/
theorem HomotopyFixedFiber.evaluate_restrict_obj (ρ : H ⟶ G)
    (A : CoherentGroupPresheafAction G F) {U : C} (y : HomotopyFixedFiber ρ A U) (a : Over U) :
    (HomotopyFixedFiber.evaluate ρ A a.left).obj
        ((HomotopyFixedFiber.restrict ρ (𝟙 _) ρ (Category.id_comp _) A a.hom).obj y) =
      ((HomotopyFixedFiber.inclusion ρ A U).obj y).obj
        ⟨op a, SingleObj.star (H.obj (op a.left))⟩ := by
  rw [HomotopyFixedFiber.evaluate_eq_inclusion_comp, Functor.comp_obj,
    HomotopyFixedFiber.inclusion_obj_restrict]
  refine congrArg ((HomotopyFixedFiber.inclusion ρ A U).obj y).obj ?_
  change (⟨op (Over.mk (𝟙 a.left ≫ a.hom)), SingleObj.star (H.obj (op a.left))⟩ :
    FixedLabels H U) = _
  rw [Category.id_comp]
  rfl

/-- A common torsion exponent in the evaluated fibre kills the corresponding
powers of finite order kernel labels. -/
theorem HomotopyFixedFiber.map_loop_pow (ρ : H ⟶ G)
    (A : CoherentGroupPresheafAction G F) {U : C} (y : HomotopyFixedFiber ρ A U) (a : Over U)
    (x : F.obj ⟨op a.left⟩)
    (hx : (actionFiberInclusion A a.left).obj x =
      ((HomotopyFixedFiber.inclusion ρ A U).obj y).obj
        ⟨op a, SingleObj.star (H.obj (op a.left))⟩)
    (N : ℕ) (hb : ∀ (γ : End x) (m : ℕ), 0 < m → γ ^ m = 1 → γ ^ N = 1)
    (k : H.obj (op a.left)) (hk : (ρ.app (op a.left)).hom k = 1)
    (m : ℕ) (hm : 0 < m) (ht : k ^ m = 1) :
    ((HomotopyFixedFiber.inclusion ρ A U).obj y).map
      (show (⟨op a, SingleObj.star (H.obj (op a.left))⟩ : FixedLabels H U) ⟶
        ⟨op a, SingleObj.star (H.obj (op a.left))⟩ from ⟨𝟙 (op a), k ^ N⟩) = 𝟙 _ := by
  let t : FixedLabels H U := ⟨op a, SingleObj.star (H.obj (op a.left))⟩
  let L : H.obj (op a.left) →* End t :=
    { toFun := fun b => End.of ⟨𝟙 (op a), b⟩
      map_one' := by
        apply End.ext
        refine Grothendieck.ext _ _ rfl ?_
        rw [eqToHom_refl, Category.id_comp]
        rfl
      map_mul' := by
        intro b c
        apply End.ext
        refine Grothendieck.ext _ _ (Category.id_comp _).symm ?_
        have aux : ∀ {p q r : SingleObj (H.obj (op a.left))} (e : p = q) (f : q ⟶ r),
            eqToHom e ≫ f = f := by
          intro p q r e f
          subst e
          exact Category.id_comp _
        rw [aux]
        change b * c = b * (H.map (𝟙 (op a.left))).hom c * 1
        rw [H.map_id, mul_one]
        rfl }
  let M := (HomotopyFixedFiber.inclusion ρ A U).obj y
  have hM : M ⋙ Pseudofunctor.Grothendieck.forget A.action = fixedLabelsToAction ρ U :=
    Functor.congr_obj (HomotopyFixedFiber.inclusion_comp_eq_const ρ A U) y
  have hv : (M.map (L k).asHom).base = 𝟙 _ := by
    refine (Functor.congr_hom hM _).trans ?_
    have h1 : (fixedLabelsToAction ρ U).map (L k).asHom =
        (fixedLabelsToAction ρ U).map (L 1).asHom := by
      refine Grothendieck.ext _ _ rfl ?_
      rw [eqToHom_refl, Category.id_comp]
      simp [fixedLabelsToAction, L, t]
      exact hk.trans (map_one (ρ.app (op a.left)).hom).symm
    rw [h1, map_one, End.one_asHom, CategoryTheory.Functor.map_id,
      Category.id_comp, eqToHom_trans, eqToHom_refl]
    rfl
  have hvert : ∀ (c : A.action.Grothendieck), (actionFiberInclusion A a.left).obj x = c →
      ∀ f : End c, f.asHom.base = 𝟙 _ → f ^ m = 1 → f ^ N = 1 := by
    rintro c rfl f hf hf'
    obtain ⟨g, rfl⟩ := actionFiberInclusion_vertical A a.left x f hf
    rw [← map_pow, ← map_one ((actionFiberInclusion A a.left).mapEnd x)] at hf'
    have hg : g ^ m = 1 := End.ext (actionFiberInclusion_map_injective A a.left _ _
      (congrArg End.asHom hf'))
    rw [← map_pow, hb g m hm hg, map_one]
  have hpow : (M.mapEnd t (L k)) ^ m = 1 := by
    rw [← map_pow, ← map_pow, ht, map_one, map_one]
  have h := hvert (M.obj t) hx (M.mapEnd t (L k)) hv hpow
  rw [← map_pow, ← map_pow] at h
  exact congrArg End.asHom h

end HodgeAtoms
