module
public meta import HodgeAtoms.Blueprint.Attr
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.LocallyQuasiIso
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_row

public noncomputable section
open CategoryTheory Opposite AlgebraicTopology
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w
variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w})
  (M N : SimplicialObject (PresheafOfModulesOfCommRing.{w} R.obj))

/-- The presheaf map into degree minus n of the sheafified tower complex. -/
def towerCochainSection (n : ℕ) :
    M.obj (op (SimplexCategory.mk n)) ⟶ (((towerCochainFunctor R).obj M).X (-(n : ℤ))).val :=
  let F := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R).obj)
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit
  let K := (alternatingFaceMapComplex _).obj (M ⋙ F)
  η.app _ ≫ (K.extendXIso ComplexShape.embeddingDownNat
    (show ComplexShape.embeddingDownNat.f n = -(n : ℤ) by rfl)).inv.val

/-- Evaluate the tower section through the unit of sheafification. -/
theorem towerCochainSection_eq (n : ℕ) :
    let F := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R).obj)
    let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit
    let K := (alternatingFaceMapComplex _).obj (M ⋙ F)
    towerCochainSection R M n = η.app _ ≫ (K.extendXIso ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f n = -(n : ℤ) by rfl)).inv.val := by
  unfold towerCochainSection
  rfl

/-- Sheafifying a tower section commutes with simplicial module maps. -/
theorem towerCochainSection_map (g : M ⟶ N) (n : ℕ) :
    towerCochainSection R M n ≫ (((towerCochainFunctor R).map g).f (-(n : ℤ))).val =
      g.app (op (SimplexCategory.mk n)) ≫ towerCochainSection R N n := by
  let F := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R).obj)
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit
  let K := (alternatingFaceMapComplex _).obj (M ⋙ F)
  let L := (alternatingFaceMapComplex _).obj (N ⋙ F)
  let f : K ⟶ L := (alternatingFaceMapComplex _).map (Functor.whiskerRight g F)
  let e := ComplexShape.embeddingDownNat
  have h : e.f n = -(n : ℤ) := rfl
  have he : (K.extendXIso e h).inv ≫ (HomologicalComplex.extendMap f e).f (-(n : ℤ)) =
      F.map (g.app (op (SimplexCategory.mk n))) ≫ (L.extendXIso e h).inv := by
    rw [HomologicalComplex.extendMap_f _ _ h, Iso.inv_hom_id_assoc]
    rfl
  let b := g.app (op (SimplexCategory.mk n))
  change (η.app _ ≫ (K.extendXIso e h).inv.val) ≫
      ((HomologicalComplex.extendMap f e).f _).val = b ≫ η.app _ ≫ (L.extendXIso e h).inv.val
  exact (congrArg (fun q => η.app (M.obj (op (SimplexCategory.mk n))) ≫ q.val) he).trans
    (congrArg (fun q => q ≫ (L.extendXIso e h).inv.val) (η.naturality b).symm)

/-- The degree-one differential is the first face minus the second. -/
theorem towerCochainSection_d :
    towerCochainSection R M 1 ≫ (((towerCochainFunctor R).obj M).d (-1) 0).val =
      (M.δ (0 : Fin 2) - M.δ (1 : Fin 2)) ≫ towerCochainSection R M 0 := by
  let F := PresheafOfModules.sheafification.{w} (𝟙 (ringCatSheaf R).obj)
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf R).obj)).unit
  let K := (alternatingFaceMapComplex _).obj (M ⋙ F)
  let e := ComplexShape.embeddingDownNat
  have h₀ : e.f 0 = 0 := rfl
  have h₁ : e.f 1 = -1 := rfl
  let b := M.δ (0 : Fin 2) - M.δ (1 : Fin 2)
  have : F.Additive := Stacks.PresheafOfModules.additive_sheafification _
  have hd : K.d 1 0 = F.map b := by
    refine (alternatingFaceMapComplex_obj_d (M ⋙ F) 0).trans ?_
    dsimp only [b]
    rw [AlternatingFaceMapComplex.objD, Fin.sum_univ_two, F.map_sub]
    simp [sub_eq_add_neg]
  have he : (K.extendXIso e h₁).inv ≫ (K.extend e).d (-1) 0 =
      F.map b ≫ (K.extendXIso e h₀).inv := by
    rw [K.extend_d_eq e h₁ h₀, Iso.inv_hom_id_assoc, hd]
  change (η.app _ ≫ (K.extendXIso e h₁).inv.val) ≫ ((K.extend e).d (-1) 0).val =
    b ≫ η.app _ ≫ (K.extendXIso e h₀).inv.val
  exact (congrArg (fun q => η.app (M.obj (op (SimplexCategory.mk 1))) ≫ q.val) he).trans
    (congrArg (fun q => q ≫ (K.extendXIso e h₀).inv.val) (η.naturality b).symm)

end HodgeAtoms.Stack
