module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.NormalSheaf
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module

public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Contracting a point of the normal cone by a point of the affine line multiplies its linear
form in the normal sheaf by the corresponding function. -/
private theorem normalCone_contraction_hom {U P : Scheme.{0}} (i : U ⟶ P) [IsClosedImmersion i]
    (T : Over U) (a : T ⟶ 𝔸(PUnit.{1}; U).asOver U)
    (z : T ⟶ (MorphismProperty.Over.forget @IsAffineHom ⊤ U).obj
      ((relativeSpec U).obj (op (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
        i.normalConeAlgebra)))) :
    relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T
        ((lift a z ≫ gradedRelativeSpecSMul i.normalConeAlgebra) ≫
          (MorphismProperty.Over.forget @IsAffineHom ⊤ U).map ((relativeSpec U).map
            (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
              i.symmetricAlgebraToNormalConeAlgebra).op)) =
      relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T
          (z ≫ (MorphismProperty.Over.forget @IsAffineHom ⊤ U).map ((relativeSpec U).map
            (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.map
              i.symmetricAlgebraToNormalConeAlgebra).op)) ≫
        Scheme.Modules.globalSectionsSmul _ (AffineSpace.homAsOverEquiv T a .unit) := by
  have key := (isModHom_relativeSpec_map_toQuasicoherentAlgebra_map _
    i.symmetricAlgebraToNormalConeAlgebra).smul_hom
  dsimp only [selfLeftAction_actionHomRight, selfLeftAction_actionObj] at key
  rw [smul_gradedRelativeSpec, smul_gradedRelativeSpec,
    gradedRelativeSpecSMul_gradedSymmetricAlgebra] at key
  rw [← relativeSpecSymmetricAlgebraPullbackHomEquiv_lift_comp_smul, Category.assoc, key,
    lift_whiskerLeft_assoc]

/-- A point of the normal cone can be scaled by a function: its linear form in the normal sheaf is
multiplied by that function. -/
theorem exists_normalCone_scaled_point {U P : Scheme.{0}} (i : U ⟶ P) [IsClosedImmersion i]
    (T : Over U) (s : Γ(T.left, ⊤)) (z : T ⟶ Over.mk i.normalConeToBase) :
    let iCone : Over.mk i.normalConeToBase ⟶
        (MorphismProperty.Over.forget @IsAffineHom ⊤ U).obj
          ((relativeSpec U).obj (op ((symmetricAlgebra U).obj i.conormal))) :=
      (MorphismProperty.Over.forget @IsAffineHom ⊤ U).map i.normalConeToNormalSheafOver
    ∃ z' : T ⟶ Over.mk i.normalConeToBase,
      relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T (z' ≫ iCone) =
        relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T (z ≫ iCone) ≫
          Scheme.Modules.globalSectionsSmul _ s := by
  intro iCone
  let a : T ⟶ 𝔸(PUnit.{1}; U).asOver U :=
    (AffineSpace.homAsOverEquiv T).symm (fun _ => s)
  have ha : AffineSpace.homAsOverEquiv T a .unit = s :=
    congrFun (Equiv.apply_symm_apply _ _) _
  let z₀ : T ⟶ (MorphismProperty.Over.forget @IsAffineHom ⊤ U).obj
      ((relativeSpec U).obj (op (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
        i.normalConeAlgebra))) := z
  have h := normalCone_contraction_hom i T a z₀
  rw [ha, ← i.normalConeToNormalSheafOver_def] at h
  exact ⟨lift a z₀ ≫ gradedRelativeSpecSMul i.normalConeAlgebra, h⟩

/-- Over every test scheme the normal cone has a point, its vertex, with linear form zero. -/
theorem exists_normalCone_vertex_point {U P : Scheme.{0}} (i : U ⟶ P) [IsClosedImmersion i]
    (T : Over U) :
    let iCone : Over.mk i.normalConeToBase ⟶
        (MorphismProperty.Over.forget @IsAffineHom ⊤ U).obj
          ((relativeSpec U).obj (op ((symmetricAlgebra U).obj i.conormal))) :=
      (MorphismProperty.Over.forget @IsAffineHom ⊤ U).map i.normalConeToNormalSheafOver
    ∃ z : T ⟶ Over.mk i.normalConeToBase,
      relativeSpecSymmetricAlgebraPullbackHomEquiv i.conormal T (z ≫ iCone) = 0 := by
  intro iCone
  have hzero : Scheme.Modules.globalSectionsSmul
      (𝟙_ T.left.Modules) (0 : Γ(T.left, ⊤)) = 0 := by
    have := Scheme.Modules.globalSectionsSmul_add
      (𝟙_ T.left.Modules) (0 : Γ(T.left, ⊤)) 0
    rw [add_zero] at this
    exact left_eq_add.mp this
  let z₀ : T ⟶ (MorphismProperty.Over.forget @IsAffineHom ⊤ U).obj
      ((relativeSpec U).obj (op (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj
        i.normalConeAlgebra))) :=
    toUnit T ≫ gradedRelativeSpecVertex i.normalConeAlgebra
  have h := normalCone_contraction_hom i T
    ((AffineSpace.homAsOverEquiv T).symm (fun _ => 0)) z₀
  rw [lift_toUnit_comp_gradedRelativeSpecVertex_comp_gradedRelativeSpecSMul] at h
  have ha : AffineSpace.homAsOverEquiv T
      ((AffineSpace.homAsOverEquiv (n := PUnit.{1}) T).symm (fun _ => 0)) .unit = 0 :=
    congrFun (Equiv.apply_symm_apply _ _) _
  rw [ha, hzero, Limits.comp_zero, ← i.normalConeToNormalSheafOver_def] at h
  exact ⟨z₀, h⟩

end HodgeAtoms.Stack
