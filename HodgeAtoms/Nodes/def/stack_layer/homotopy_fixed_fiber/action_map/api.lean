module

-- Functoriality of the homotopy fixed fibre in the action: a 1-cell between the action
-- pseudofunctors of two coherent group-presheaf actions on the same base induces a functor
-- between the homotopy fixed fibres. Each lift is postcomposed with the Grothendieck
-- construction of the action map, which is functorial and compatible with the projection
-- to the label category (Pseudofunctor.Grothendieck.map_comp_forget).

public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.api
public import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.api
import all HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict.api

public section

open CategoryTheory CategoryTheory.Functor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z r

namespace HodgeAtoms.HomotopyFixedFiber

variable {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{r}}
variable {H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G)
variable {F F' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
variable (A : CoherentGroupPresheafAction G F) (A' : CoherentGroupPresheafAction G F')
variable (f : A.action ⟶ A'.action) (U : C)

/-- A 1-cell between the action pseudofunctors of two coherent actions induces a
functor between the corresponding homotopy fixed fibres. The lift of each fixed point is
postcomposed with the Grothendieck construction of the action map. -/
noncomputable def map : HomotopyFixedFiber ρ A U ⥤ HomotopyFixedFiber ρ A' U := by
  let forgetA' := (Functor.whiskeringRight (FixedLabels H U) _ _).obj
    (Pseudofunctor.Grothendieck.forget A'.action)
  let incl := HomotopyFixedFiber.inclusion ρ A U
  let lift := (Functor.whiskeringRight (FixedLabels H U) _ _).obj
    (Pseudofunctor.Grothendieck.map f)
  refine Functor.Fiber.inducedFunctor (p := forgetA') (S := fixedLabelsToAction ρ U)
    (F := incl ⋙ lift) ?_
  have comm : lift ⋙ forgetA' = (Functor.whiskeringRight (FixedLabels H U) _ _).obj
      (Pseudofunctor.Grothendieck.forget A.action) := rfl
  exact (congrArg (incl ⋙ ·) comm).trans (inclusion_comp_eq_const ρ A U)

/-- The induced functor on fibres is determined on the nose over the inclusion:
it postcomposes each lift with the Grothendieck construction of the action map. -/
theorem map_inclusion :
    map ρ A A' f U ⋙ HomotopyFixedFiber.inclusion ρ A' U =
      HomotopyFixedFiber.inclusion ρ A U ⋙
        (Functor.whiskeringRight (FixedLabels H U) _ _).obj
          (Pseudofunctor.Grothendieck.map f) := by
  unfold HomotopyFixedFiber map
  exact Functor.Fiber.inducedFunctor_comp _

/-- The induced functor on fibres commutes with restriction along a change of
test object and group labels: restrict then map equals map then restrict. -/
theorem map_restrict {K : Cᵒᵖ ⥤ GrpCat.{r}} (σ : K ⟶ H) (τ : K ⟶ G) (h : σ ≫ ρ = τ)
    {V U : C} (g : V ⟶ U) (f : A.action ⟶ A'.action) :
    HomotopyFixedFiber.restrict ρ σ τ h A g ⋙ map τ A A' f V =
      map ρ A A' f U ⋙ HomotopyFixedFiber.restrict ρ σ τ h A' g := by
  have hW : (Functor.whiskeringLeft (FixedLabels K V) _ _).obj (changeFixedLabels σ g) ⋙
        (Functor.whiskeringRight (FixedLabels K V) _ _).obj
          (Pseudofunctor.Grothendieck.map f) =
      (Functor.whiskeringRight (FixedLabels H U) _ _).obj
          (Pseudofunctor.Grothendieck.map f) ⋙
        (Functor.whiskeringLeft (FixedLabels K V) _ _).obj (changeFixedLabels σ g) :=
    rfl
  have h1 : map τ A A' f V ⋙ HomotopyFixedFiber.inclusion τ A' V =
      HomotopyFixedFiber.inclusion τ A V ⋙
        (Functor.whiskeringRight (FixedLabels K V) _ _).obj
          (Pseudofunctor.Grothendieck.map f) :=
    map_inclusion τ A A' f V
  have h2 : HomotopyFixedFiber.restrict ρ σ τ h A g ⋙
        HomotopyFixedFiber.inclusion τ A V =
      HomotopyFixedFiber.inclusion ρ A U ⋙
        (Functor.whiskeringLeft (FixedLabels K V) _ _).obj (changeFixedLabels σ g) :=
    HomotopyFixedFiber.restrict_comp_inclusion ρ σ τ h A g
  have h3 : HomotopyFixedFiber.restrict ρ σ τ h A' g ⋙
        HomotopyFixedFiber.inclusion τ A' V =
      HomotopyFixedFiber.inclusion ρ A' U ⋙
        (Functor.whiskeringLeft (FixedLabels K V) _ _).obj (changeFixedLabels σ g) :=
    HomotopyFixedFiber.restrict_comp_inclusion ρ σ τ h A' g
  have h4 : map ρ A A' f U ⋙ HomotopyFixedFiber.inclusion ρ A' U =
      HomotopyFixedFiber.inclusion ρ A U ⋙
        (Functor.whiskeringRight (FixedLabels H U) _ _).obj
          (Pseudofunctor.Grothendieck.map f) :=
    map_inclusion ρ A A' f U
  have hGF : HomotopyFixedFiber.restrict ρ σ τ h A g ⋙
        (map τ A A' f V ⋙ HomotopyFixedFiber.inclusion τ A' V) =
      map ρ A A' f U ⋙
        (HomotopyFixedFiber.restrict ρ σ τ h A' g ⋙
          HomotopyFixedFiber.inclusion τ A' V) :=
    calc HomotopyFixedFiber.restrict ρ σ τ h A g ⋙
            (map τ A A' f V ⋙ HomotopyFixedFiber.inclusion τ A' V)
        = HomotopyFixedFiber.restrict ρ σ τ h A g ⋙
            (HomotopyFixedFiber.inclusion τ A V ⋙
              (Functor.whiskeringRight (FixedLabels K V) _ _).obj
                (Pseudofunctor.Grothendieck.map f)) :=
          congrArg _ h1
      _ = (HomotopyFixedFiber.restrict ρ σ τ h A g ⋙
            HomotopyFixedFiber.inclusion τ A V) ⋙
            (Functor.whiskeringRight (FixedLabels K V) _ _).obj
              (Pseudofunctor.Grothendieck.map f) :=
          (Functor.assoc _ _ _).symm
      _ = (HomotopyFixedFiber.inclusion ρ A U ⋙
            (Functor.whiskeringLeft (FixedLabels K V) _ _).obj (changeFixedLabels σ g)) ⋙
            (Functor.whiskeringRight (FixedLabels K V) _ _).obj
              (Pseudofunctor.Grothendieck.map f) :=
          congrArg (· ⋙ (Functor.whiskeringRight (FixedLabels K V) _ _).obj
            (Pseudofunctor.Grothendieck.map f)) h2
      _ = HomotopyFixedFiber.inclusion ρ A U ⋙
            ((Functor.whiskeringLeft (FixedLabels K V) _ _).obj (changeFixedLabels σ g) ⋙
              (Functor.whiskeringRight (FixedLabels K V) _ _).obj
                (Pseudofunctor.Grothendieck.map f)) :=
          Functor.assoc _ _ _
      _ = HomotopyFixedFiber.inclusion ρ A U ⋙
            ((Functor.whiskeringRight (FixedLabels H U) _ _).obj
                (Pseudofunctor.Grothendieck.map f) ⋙
              (Functor.whiskeringLeft (FixedLabels K V) _ _).obj (changeFixedLabels σ g)) :=
          congrArg _ hW
      _ = (HomotopyFixedFiber.inclusion ρ A U ⋙
            (Functor.whiskeringRight (FixedLabels H U) _ _).obj
              (Pseudofunctor.Grothendieck.map f)) ⋙
            (Functor.whiskeringLeft (FixedLabels K V) _ _).obj (changeFixedLabels σ g) :=
          (Functor.assoc _ _ _).symm
      _ = (map ρ A A' f U ⋙ HomotopyFixedFiber.inclusion ρ A' U) ⋙
            (Functor.whiskeringLeft (FixedLabels K V) _ _).obj (changeFixedLabels σ g) :=
          congrArg (· ⋙ (Functor.whiskeringLeft (FixedLabels K V) _ _).obj
            (changeFixedLabels σ g)) h4.symm
      _ = map ρ A A' f U ⋙
            (HomotopyFixedFiber.inclusion ρ A' U ⋙
              (Functor.whiskeringLeft (FixedLabels K V) _ _).obj (changeFixedLabels σ g)) :=
          Functor.assoc _ _ _
      _ = map ρ A A' f U ⋙
            (HomotopyFixedFiber.restrict ρ σ τ h A' g ⋙
              HomotopyFixedFiber.inclusion τ A' V) :=
          congrArg _ h3.symm
  let incl' := HomotopyFixedFiber.inclusion τ A' V
  let forgetA' := (Functor.whiskeringRight (FixedLabels K V) _ _).obj
    (Pseudofunctor.Grothendieck.forget A'.action)
  have hObj : ∀ x, (HomotopyFixedFiber.restrict ρ σ τ h A g ⋙ map τ A A' f V).obj x =
      (map ρ A A' f U ⋙ HomotopyFixedFiber.restrict ρ σ τ h A' g).obj x := by
    intro x
    exact Functor.Fiber.fiberInclusion_obj_inj
      (p := forgetA') (S := fixedLabelsToAction τ V)
      (congrArg (fun F : HomotopyFixedFiber ρ A U ⥤ (FixedLabels K V ⥤ A'.action.Grothendieck) =>
        F.obj x) hGF)
  have hMap : ∀ (x y : HomotopyFixedFiber ρ A U) (b : x ⟶ y),
      (HomotopyFixedFiber.restrict ρ σ τ h A g ⋙ map τ A A' f V).map b ≍
        (map ρ A A' f U ⋙ HomotopyFixedFiber.restrict ρ σ τ h A' g).map b := by
    intro x y b
    let F' : HomotopyFixedFiber ρ A U ⥤ HomotopyFixedFiber τ A' V :=
      HomotopyFixedFiber.restrict ρ σ τ h A g ⋙ map τ A A' f V
    let G' : HomotopyFixedFiber ρ A U ⥤ HomotopyFixedFiber τ A' V :=
      map ρ A A' f U ⋙ HomotopyFixedFiber.restrict ρ σ τ h A' g
    have hx : incl'.obj (F'.obj x) = incl'.obj (G'.obj x) :=
      congrArg (fun z => incl'.obj z) (hObj x)
    have hy : incl'.obj (F'.obj y) = incl'.obj (G'.obj y) :=
      congrArg (fun z => incl'.obj z) (hObj y)
    have h1 := Functor.hcongr_hom hGF b
    have h2 := (conj_eqToHom_iff_heq _ _ hx hy).mpr h1
    have e1 : incl'.map (eqToHom (hObj x)) = eqToHom hx := eqToHom_map incl' (hObj x)
    have e2 : incl'.map (eqToHom (hObj y).symm) = eqToHom hy.symm := eqToHom_map incl' (hObj y).symm
    have step : incl'.map (F'.map b) =
        incl'.map (eqToHom (hObj x) ≫ G'.map b ≫ eqToHom (hObj y).symm) := by
      calc incl'.map (F'.map b)
          = eqToHom hx ≫ incl'.map (G'.map b) ≫ eqToHom hy.symm := h2
        _ = incl'.map (eqToHom (hObj x)) ≫ incl'.map (G'.map b) ≫
              incl'.map (eqToHom (hObj y).symm) := by rw [← e1, ← e2]
        _ = incl'.map (eqToHom (hObj x) ≫ G'.map b ≫ eqToHom (hObj y).symm) := by
            rw [← Functor.map_comp, ← Functor.map_comp]
    have hEq : F'.map b = eqToHom (hObj x) ≫ G'.map b ≫ eqToHom (hObj y).symm :=
      (Functor.Fiber.fiberInclusion (p := forgetA') (S := fixedLabelsToAction τ V)).map_injective
        step
    exact (conj_eqToHom_iff_heq (F'.map b) (G'.map b) (hObj x) (hObj y)).mp hEq
  exact CategoryTheory.Functor.hext hObj hMap

/-- The induced functor on homotopy fixed fibres of an identity action map is the
identity functor. -/
theorem map_id : map ρ A A (𝟙 A.action) U = 𝟭 _ := by
  have hGF : map ρ A A (𝟙 A.action) U ⋙ HomotopyFixedFiber.inclusion ρ A U =
      HomotopyFixedFiber.inclusion ρ A U := by
    rw [map_inclusion,
      congrArg ((Functor.whiskeringRight (FixedLabels H U) _ _).obj)
        (Pseudofunctor.Grothendieck.map_id_eq A.action)]
    rfl
  let incl' := HomotopyFixedFiber.inclusion ρ A U
  let forgetA := (Functor.whiskeringRight (FixedLabels H U) _ _).obj
    (Pseudofunctor.Grothendieck.forget A.action)
  have hObj : ∀ x, (map ρ A A (𝟙 A.action) U).obj x = x := by
    intro x
    exact Functor.Fiber.fiberInclusion_obj_inj
      (p := forgetA) (S := fixedLabelsToAction ρ U)
      (congrArg (fun F : HomotopyFixedFiber ρ A U ⥤ (FixedLabels H U ⥤ A.action.Grothendieck) =>
        F.obj x) hGF)
  have hMap : ∀ (x y : HomotopyFixedFiber ρ A U) (b : x ⟶ y),
      (map ρ A A (𝟙 A.action) U).map b ≍ b := by
    intro x y b
    have hx : incl'.obj ((map ρ A A (𝟙 A.action) U).obj x) = incl'.obj x :=
      congrArg (fun z => incl'.obj z) (hObj x)
    have hy : incl'.obj ((map ρ A A (𝟙 A.action) U).obj y) = incl'.obj y :=
      congrArg (fun z => incl'.obj z) (hObj y)
    have h1 := Functor.hcongr_hom hGF b
    have h2 := (conj_eqToHom_iff_heq _ _ hx hy).mpr h1
    have e1 : incl'.map (eqToHom (hObj x)) = eqToHom hx := eqToHom_map incl' (hObj x)
    have e2 : incl'.map (eqToHom (hObj y).symm) = eqToHom hy.symm := eqToHom_map incl' (hObj y).symm
    have step : incl'.map ((map ρ A A (𝟙 A.action) U).map b) =
        incl'.map (eqToHom (hObj x) ≫ b ≫ eqToHom (hObj y).symm) := by
      calc incl'.map ((map ρ A A (𝟙 A.action) U).map b)
          = eqToHom hx ≫ incl'.map b ≫ eqToHom hy.symm := h2
        _ = incl'.map (eqToHom (hObj x)) ≫ incl'.map b ≫
              incl'.map (eqToHom (hObj y).symm) := by rw [← e1, ← e2]
        _ = incl'.map (eqToHom (hObj x) ≫ b ≫ eqToHom (hObj y).symm) := by
            rw [← Functor.map_comp, ← Functor.map_comp]
    have hEq : (map ρ A A (𝟙 A.action) U).map b =
        eqToHom (hObj x) ≫ b ≫ eqToHom (hObj y).symm :=
      (Functor.Fiber.fiberInclusion (p := forgetA) (S := fixedLabelsToAction ρ U)).map_injective
        step
    exact (conj_eqToHom_iff_heq _ _ (hObj x) (hObj y)).mp hEq
  exact CategoryTheory.Functor.hext hObj hMap

/-- The induced functor on homotopy fixed fibres preserves composition of action
1-cells. -/
theorem map_comp {F'' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (A'' : CoherentGroupPresheafAction G F'')
    (f : A.action ⟶ A'.action) (g : A'.action ⟶ A''.action) :
    map ρ A A' f U ⋙ map ρ A' A'' g U = map ρ A A'' (f ≫ g) U := by
  have h1 : map ρ A' A'' g U ⋙ HomotopyFixedFiber.inclusion ρ A'' U =
      HomotopyFixedFiber.inclusion ρ A' U ⋙
        (Functor.whiskeringRight (FixedLabels H U) _ _).obj
          (Pseudofunctor.Grothendieck.map g) :=
    map_inclusion _ A' A'' g U
  have h2 : map ρ A A' f U ⋙ HomotopyFixedFiber.inclusion ρ A' U =
      HomotopyFixedFiber.inclusion ρ A U ⋙
        (Functor.whiskeringRight (FixedLabels H U) _ _).obj
          (Pseudofunctor.Grothendieck.map f) :=
    map_inclusion _ A A' f U
  have h3 : map ρ A A'' (f ≫ g) U ⋙ HomotopyFixedFiber.inclusion ρ A'' U =
      HomotopyFixedFiber.inclusion ρ A U ⋙
        (Functor.whiskeringRight (FixedLabels H U) _ _).obj
          (Pseudofunctor.Grothendieck.map (f ≫ g)) :=
    map_inclusion _ A A'' (f ≫ g) U
  have hGF : map ρ A A' f U ⋙ map ρ A' A'' g U ⋙ HomotopyFixedFiber.inclusion ρ A'' U =
      map ρ A A'' (f ≫ g) U ⋙ HomotopyFixedFiber.inclusion ρ A'' U :=
    calc map ρ A A' f U ⋙ (map ρ A' A'' g U ⋙
            HomotopyFixedFiber.inclusion ρ A'' U)
        = map ρ A A' f U ⋙ (HomotopyFixedFiber.inclusion ρ A' U ⋙
            (Functor.whiskeringRight (FixedLabels H U) _ _).obj
              (Pseudofunctor.Grothendieck.map g)) := congrArg _ h1
      _ = (map ρ A A' f U ⋙ HomotopyFixedFiber.inclusion ρ A' U) ⋙
            (Functor.whiskeringRight (FixedLabels H U) _ _).obj
              (Pseudofunctor.Grothendieck.map g) := (Functor.assoc _ _ _).symm
      _ = (HomotopyFixedFiber.inclusion ρ A U ⋙
            (Functor.whiskeringRight (FixedLabels H U) _ _).obj
              (Pseudofunctor.Grothendieck.map f)) ⋙
            (Functor.whiskeringRight (FixedLabels H U) _ _).obj
              (Pseudofunctor.Grothendieck.map g) :=
          congrArg (· ⋙ _) h2
      _ = HomotopyFixedFiber.inclusion ρ A U ⋙
            (Functor.whiskeringRight (FixedLabels H U) _ _).obj
              (Pseudofunctor.Grothendieck.map f ⋙ Pseudofunctor.Grothendieck.map g) := rfl
      _ = HomotopyFixedFiber.inclusion ρ A U ⋙
            (Functor.whiskeringRight (FixedLabels H U) _ _).obj
              (Pseudofunctor.Grothendieck.map (f ≫ g)) :=
          congrArg (fun X : A.action.Grothendieck ⥤ A''.action.Grothendieck =>
            HomotopyFixedFiber.inclusion ρ A U ⋙ (Functor.whiskeringRight (FixedLabels H U) _ _).obj X)
            (Pseudofunctor.Grothendieck.map_comp_eq f g).symm
      _ = map ρ A A'' (f ≫ g) U ⋙ HomotopyFixedFiber.inclusion ρ A'' U := h3.symm
  let incl' := HomotopyFixedFiber.inclusion ρ A'' U
  let forgetA'' := (Functor.whiskeringRight (FixedLabels H U) _ _).obj
    (Pseudofunctor.Grothendieck.forget A''.action)
  have hObj : ∀ x,
      (map ρ A A' f U ⋙ map ρ A' A'' g U).obj x = (map ρ A A'' (f ≫ g) U).obj x := by
    intro x
    exact Functor.Fiber.fiberInclusion_obj_inj
      (p := forgetA'') (S := fixedLabelsToAction ρ U)
      (congrArg
        (fun F : HomotopyFixedFiber ρ A U ⥤ (FixedLabels H U ⥤ A''.action.Grothendieck) =>
          F.obj x) hGF)
  have hMap : ∀ (x y : HomotopyFixedFiber ρ A U) (b : x ⟶ y),
      (map ρ A A' f U ⋙ map ρ A' A'' g U).map b ≍ (map ρ A A'' (f ≫ g) U).map b := by
    intro x y b
    let F' : HomotopyFixedFiber ρ A U ⥤ HomotopyFixedFiber ρ A'' U :=
      map ρ A A' f U ⋙ map ρ A' A'' g U
    let G' : HomotopyFixedFiber ρ A U ⥤ HomotopyFixedFiber ρ A'' U :=
      map ρ A A'' (f ≫ g) U
    have hx : incl'.obj (F'.obj x) = incl'.obj (G'.obj x) :=
      congrArg (fun z => incl'.obj z) (hObj x)
    have hy : incl'.obj (F'.obj y) = incl'.obj (G'.obj y) :=
      congrArg (fun z => incl'.obj z) (hObj y)
    have h1 := Functor.hcongr_hom hGF b
    have h2 := (conj_eqToHom_iff_heq _ _ hx hy).mpr h1
    have e1 : incl'.map (eqToHom (hObj x)) = eqToHom hx := eqToHom_map incl' (hObj x)
    have e2 : incl'.map (eqToHom (hObj y).symm) = eqToHom hy.symm := eqToHom_map incl' (hObj y).symm
    have step : incl'.map (F'.map b) =
        incl'.map (eqToHom (hObj x) ≫ G'.map b ≫ eqToHom (hObj y).symm) := by
      calc incl'.map (F'.map b)
          = eqToHom hx ≫ incl'.map (G'.map b) ≫ eqToHom hy.symm := h2
        _ = incl'.map (eqToHom (hObj x)) ≫ incl'.map (G'.map b) ≫
              incl'.map (eqToHom (hObj y).symm) := by rw [← e1, ← e2]
        _ = incl'.map (eqToHom (hObj x) ≫ G'.map b ≫ eqToHom (hObj y).symm) := by
            rw [← Functor.map_comp, ← Functor.map_comp]
    have hEq : F'.map b = eqToHom (hObj x) ≫ G'.map b ≫ eqToHom (hObj y).symm :=
      (Functor.Fiber.fiberInclusion (p := forgetA'') (S := fixedLabelsToAction ρ U)).map_injective
        step
    exact (conj_eqToHom_iff_heq (F'.map b) (G'.map b) (hObj x) (hObj y)).mp hEq
  exact CategoryTheory.Functor.hext hObj hMap

end HodgeAtoms.HomotopyFixedFiber
