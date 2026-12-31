module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

/-- For a flat group scheme, the action map and the projection of an equivariant morphism both
give Cartesian squares, and the action and projection maps of the target are flat. -/
@[blueprint "equivariant_action_squares"]
theorem equivariantActionSquares {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    {Z W : Over S} [ModObj G Z] [ModObj G W] (i : Z ⟶ W) [IsModHom G i] :
    IsPullback (G ◁ i).left (snd G Z).left (snd G W).left i.left ∧
    IsPullback (G ◁ i).left (ModObj.smul (M := G) (X := Z)).left
      (ModObj.smul (M := G) (X := W)).left i.left ∧
    Flat (snd G W).left ∧ Flat (ModObj.smul (M := G) (X := W)).left := by
  have act (Y : Over S) [ModObj G Y] (Q : Over S) (f : Q ⟶ G) (y : Q ⟶ Y) :
      f • y = lift f y ≫ ModObj.smul (M := G) (X := Y) := rfl
  let shear (Y : Over S) [ModObj G Y] : G ⊗ Y ≅ G ⊗ Y :=
    { hom := lift (fst G Y) (ModObj.smul (M := G) (X := Y))
      inv := lift (fst G Y) ((ι[G] ▷ Y) ≫ ModObj.smul (M := G) (X := Y))
      hom_inv_id := by
        let : MulAction (G ⊗ Y ⟶ G) (G ⊗ Y ⟶ Y) := Hom.mulAction (G ⊗ Y)
        let : Group (G ⊗ Y ⟶ G) := Hom.group
        have h : (fst G Y)⁻¹ • fst G Y • snd G Y = snd G Y := inv_smul_smul _ _
        simp only [act, lift_fst_snd, Category.id_comp, Hom.inv_def] at h
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simpa using h
      inv_hom_id := by
        let : MulAction (G ⊗ Y ⟶ G) (G ⊗ Y ⟶ Y) := Hom.mulAction (G ⊗ Y)
        let : Group (G ⊗ Y ⟶ G) := Hom.group
        have h : fst G Y • (fst G Y)⁻¹ • snd G Y = snd G Y := smul_inv_smul _ _
        simp only [act, Hom.inv_def] at h
        have e : lift (fst G Y ≫ ι[G]) (snd G Y) = ι[G] ▷ Y := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [e] at h
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simpa using h }
  have hsnd (Y : Over S) [ModObj G Y] : (shear Y).hom ≫ snd G Y = ModObj.smul (M := G) (X := Y) :=
    lift_snd _ _
  have sqsnd : IsPullback (G ◁ i) (snd G Z) (snd G W) i := by
    refine ⟨⟨whiskerLeft_snd _ _⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => lift (s.fst ≫ fst G W) s.snd) ?_ ?_ ?_⟩⟩
    · intro s
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simpa using s.condition.symm
    · intro s
      simp
    · intro s m h₁ h₂
      apply CartesianMonoidalCategory.hom_ext
      · simp [← h₁]
      · simpa using h₂
  have sqsm : IsPullback (G ◁ i) (ModObj.smul (M := G) (X := Z))
      (ModObj.smul (M := G) (X := W)) i := by
    have hsh : IsPullback (G ◁ i) (shear Z).hom (shear W).hom (G ◁ i) := by
      have : IsIso (shear Z).hom := (shear Z).isIso_hom
      have : IsIso (shear W).hom := (shear W).isIso_hom
      refine IsPullback.of_vert_isIso ⟨?_⟩
      apply CartesianMonoidalCategory.hom_ext
      · simp [shear]
      · simp only [shear, Category.assoc, lift_snd, whiskerLeft_snd]
        rw [lift_snd_assoc]
        exact ‹IsModHom G i›.smul_hom.symm
    have := hsh.paste_vert sqsnd
    rwa [hsnd, hsnd] at this
  have flat : Flat (snd G W).left := by
    change Flat (pullback.snd G.hom W.hom)
    infer_instance
  refine ⟨sqsnd.map (Over.forget S), sqsm.map (Over.forget S), flat, ?_⟩
  have : IsIso (shear W).hom := (shear W).isIso_hom
  have : IsIso (shear W).hom.left := inferInstanceAs (IsIso ((Over.forget S).map (shear W).hom))
  rw [← hsnd W, Over.comp_left]
  infer_instance

end HodgeAtoms
