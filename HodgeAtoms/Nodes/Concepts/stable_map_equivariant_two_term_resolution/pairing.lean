module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.ExactPairing
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

namespace HodgeAtoms

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  {X Y Z A B L : C}

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism of objects with specified right duals lifts to an isomorphism of the duals preserving evaluation. -/
theorem framePairingLift
    [ExactPairing X A] [ExactPairing Y B] (u : X ≅ Y) :
    ∃ v : A ≅ B, (v.hom ⊗ₘ u.hom) ≫ ε_ Y B = ε_ X A := by
  let : HasRightDual X := ⟨A⟩
  let : HasRightDual Y := ⟨B⟩
  refine ⟨u.symm.rightAdjointMate, ?_⟩
  rw [tensorHom_def', Category.assoc, Iso.rightAdjointMate_hom]
  change A ◁ u.hom ≫ (rightAdjointMate u.inv ▷ Y) ≫ ε_ Y B = _
  erw [rightAdjointMate_comp_evaluation u.inv, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    u.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Two morphisms of duals compatible with the same isomorphism on the original objects are equal. -/
theorem framePairingCancel
    [ExactPairing Y B] (u : X ⟶ Y) [IsIso u] (v w : A ⟶ B)
    (h : (v ⊗ₘ u) ≫ ε_ Y B = (w ⊗ₘ u) ≫ ε_ Y B) : v = w := by
  let : HasRightDual Y := ⟨B⟩
  rw [tensorHom_def', tensorHom_def', Category.assoc, Category.assoc, cancel_epi] at h
  have he := congrArg (tensorRightHomEquiv A Y B (𝟙_ C)) h
  erw [tensorRightHomEquiv_whiskerRight_comp_evaluation (X := Y) v,
    tensorRightHomEquiv_whiskerRight_comp_evaluation (X := Y) w, cancel_mono] at he
  exact he

set_option backward.isDefEq.respectTransparency false in
/-- Composites of maps preserving two successive pairings preserve the outer pairings. -/
theorem framePairingComp
    {p : A ⊗ X ⟶ 𝟙_ C} {q : B ⊗ Y ⟶ 𝟙_ C} {r : L ⊗ Z ⟶ 𝟙_ C}
    {f : X ⟶ Y} {g : Y ⟶ Z} {u : A ⟶ B} {v : B ⟶ L}
    (h : (u ⊗ₘ f) ≫ q = p) (k : (v ⊗ₘ g) ≫ r = q) :
    ((u ≫ v) ⊗ₘ (f ≫ g)) ≫ r = p := by
  rw [← tensorHom_comp_tensorHom, Category.assoc, k, h]

set_option backward.isDefEq.respectTransparency false in
/-- The inverses of a pair of isomorphisms preserving a pairing also preserve the pairing. -/
theorem framePairingInverse
    {p : A ⊗ X ⟶ 𝟙_ C} {q : B ⊗ Y ⟶ 𝟙_ C}
    (u : A ≅ B) (f : X ≅ Y) (h : (u.hom ⊗ₘ f.hom) ≫ q = p) :
    (u.inv ⊗ₘ f.inv) ≫ p = q := by
  rw [← h, ← Category.assoc, tensorHom_comp_tensorHom, u.inv_hom_id, f.inv_hom_id]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- A strong monoidal functor transports compatibility with pairings. -/
theorem framePairingMap
    (F : C ⥤ D) [F.Monoidal]
    {p : A ⊗ X ⟶ 𝟙_ C} {q : B ⊗ Y ⟶ 𝟙_ C}
    {f : X ⟶ Y} {u : A ⟶ B} (h : (u ⊗ₘ f) ≫ q = p) :
    (F.map u ⊗ₘ F.map f) ≫ μ F B Y ≫ F.map q ≫ η F =
      μ F A X ≫ F.map p ≫ η F := by
  rw [← Category.assoc, μ_natural, Category.assoc, ← Category.assoc (F.map _),
    ← F.map_comp, h]

set_option backward.isDefEq.respectTransparency false in
/-- The components of a monoidal natural transformation between strong monoidal functors respect the transported pairing. -/
theorem framePairingNat
    {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (α : F ⟶ G) [NatTrans.IsMonoidal α]
    (p : A ⊗ X ⟶ 𝟙_ C) :
    (α.app A ⊗ₘ α.app X) ≫ μ G A X ≫ G.map p ≫ η G =
      μ F A X ≫ F.map p ≫ η F := by
  rw [← Category.assoc, ← NatTrans.IsMonoidal.tensor, Category.assoc, ← Category.assoc (α.app _),
    ← α.naturality, Category.assoc]
  refine congrArg (fun k => μ F A X ≫ F.map p ≫ k) ?_
  apply (cancel_epi (ε F)).mp
  rw [← Category.assoc, NatTrans.IsMonoidal.unit]
  simp

end HodgeAtoms
