module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Group

public section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms.Stack

/-- Scaling a point of `Spec_U (Sym F)` by a regular function on the test scheme: the point
whose linear functional is multiplied by `s`. This is the `scale` of
`conormalQuotientScalarModel`, over the relative spectrum point type. -/
noncomputable def conormalScalePoint {U : Scheme.{0}} (F : QuasicoherentSheaf U) (T : Over U)
    (s : Γ(T.left, ⊤))
    (x : T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj F)))) :
    T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj F))) :=
  CartesianMonoidalCategory.lift ((AffineSpace.homAsOverEquiv (n := PUnit.{1}) T).symm (fun _ => s)) x ≫
    relativeSpecSymmetricAlgebraSMul F

/-- The zero point of `Spec_U (Sym F)` over a test scheme `T`: the point with zero linear
functional. -/
noncomputable def conormalZeroPoint {U : Scheme.{0}} (F : QuasicoherentSheaf U) (T : Over U) :
    T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj F))) :=
  (relativeSpecSymmetricAlgebraPullbackHomEquiv F T).symm 0

/-- The linear functional of a scaled point is the functional multiplied by the scalar. -/
theorem conormalScalePoint_pullbackHomEquiv {U : Scheme.{0}} (F : QuasicoherentSheaf U)
    (T : Over U) (s : Γ(T.left, ⊤))
    (x : T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj F)))) :
    relativeSpecSymmetricAlgebraPullbackHomEquiv F T (conormalScalePoint F T s x) =
      relativeSpecSymmetricAlgebraPullbackHomEquiv F T x ≫
        Scheme.Modules.globalSectionsSmul _ s := by
  have h := relativeSpecSymmetricAlgebraPullbackHomEquiv_lift_comp_smul F
    ((AffineSpace.homAsOverEquiv (n := PUnit.{1}) T).symm (fun _ => s)) x
  have hs : AffineSpace.homAsOverEquiv T
      ((AffineSpace.homAsOverEquiv (n := PUnit.{1}) T).symm (fun _ => s)) PUnit.unit = s :=
    congrFun (Equiv.apply_symm_apply _ _) PUnit.unit
  rw [hs] at h
  exact h

/-- Scaling by `1` is the identity on points. -/
theorem conormalScalePoint_one {U : Scheme.{0}} (F : QuasicoherentSheaf U) (T : Over U)
    (x : T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj F)))) :
    conormalScalePoint F T 1 x = x := by
  apply (relativeSpecSymmetricAlgebraPullbackHomEquiv F T).injective
  rw [conormalScalePoint_pullbackHomEquiv, Scheme.Modules.globalSectionsSmul_one,
    Category.comp_id]

/-- Scaling by `0` is the constant zero point, independently of the point. -/
theorem conormalScalePoint_zero {U : Scheme.{0}} (F : QuasicoherentSheaf U) (T : Over U)
    (x : T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj F)))) :
    conormalScalePoint F T 0 x = conormalZeroPoint F T := by
  apply (relativeSpecSymmetricAlgebraPullbackHomEquiv F T).injective
  rw [conormalScalePoint_pullbackHomEquiv, Scheme.Modules.globalSectionsSmul_zero]
  simp [conormalZeroPoint]

/-- Scaling is multiplicative: `scale (r * t) = scale r ∘ scale t` on points. -/
theorem conormalScalePoint_mul {U : Scheme.{0}} (F : QuasicoherentSheaf U) (T : Over U)
    (r t : Γ(T.left, ⊤))
    (x : T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj F)))) :
    conormalScalePoint F T (r * t) x =
      conormalScalePoint F T r (conormalScalePoint F T t x) := by
  apply (relativeSpecSymmetricAlgebraPullbackHomEquiv F T).injective
  simp only [conormalScalePoint_pullbackHomEquiv, Scheme.Modules.globalSectionsSmul_mul,
    Category.assoc]

/-- Scaling commutes with restriction of points along a map of test schemes. -/
theorem conormalScalePoint_restrict {U : Scheme.{0}} (F : QuasicoherentSheaf U)
    {T' T : Over U} (f : T' ⟶ T) (s : Γ(T.left, ⊤))
    (x : T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj F)))) :
    conormalScalePoint F T' (f.left.appTop s) (f ≫ x) = f ≫ conormalScalePoint F T s x := by
  apply (relativeSpecSymmetricAlgebraPullbackHomEquiv F T').injective
  rw [conormalScalePoint_pullbackHomEquiv, relativeSpecSymmetricAlgebraPullbackHomEquiv_comp,
    relativeSpecSymmetricAlgebraPullbackHomEquiv_comp, conormalScalePoint_pullbackHomEquiv,
    Functor.map_comp, Scheme.Modules.pullback_map_globalSectionsSmul]
  simp only [Category.assoc]
  rw [← Scheme.Modules.globalSectionsSmul_naturality
    (Scheme.Modules.pullbackObjUnitIso f.left).hom (f.left.appTop s)]

/-- Scaling commutes with the relative spectrum map of `d`: scaling a group point and then
applying `δ_d`, or applying `δ_d` and then scaling the cone point, agree. -/
theorem conormalScalePoint_map_d {U : Scheme.{0}} {E H : QuasicoherentSheaf U} (d : E ⟶ H)
    (T : Over U) (s : Γ(T.left, ⊤))
    (x : T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H)))) :
    conormalScalePoint E T s
        (x ≫ (MorphismProperty.Over.forget _ _ U).map
          ((relativeSpec U).map ((symmetricAlgebra U).map d).op)) =
      conormalScalePoint H T s x ≫ (MorphismProperty.Over.forget _ _ U).map
        ((relativeSpec U).map ((symmetricAlgebra U).map d).op) := by
  apply (relativeSpecSymmetricAlgebraPullbackHomEquiv E T).injective
  simp only [conormalScalePoint_pullbackHomEquiv,
    relativeSpecSymmetricAlgebraPullbackHomEquiv_comp_relativeSpec_map, Category.assoc]

/-- Scaling fixes the zero point. -/
theorem conormalScalePoint_zeroPoint {U : Scheme.{0}} (F : QuasicoherentSheaf U) (T : Over U)
    (s : Γ(T.left, ⊤)) :
    conormalScalePoint F T s (conormalZeroPoint F T) = conormalZeroPoint F T := by
  apply (relativeSpecSymmetricAlgebraPullbackHomEquiv F T).injective
  rw [conormalScalePoint_pullbackHomEquiv]
  simp [conormalZeroPoint]

/-- Scaling distributes over the translation action through `d`: scaling a translate of a cone
point by `s` is the translate of the scaled cone point by the group point scaled by the same
`s`. This is the simultaneous scaling of the acting group and the cone. -/
theorem conormalScalePoint_vadd {U : Scheme.{0}} {E H : QuasicoherentSheaf U} (d : E ⟶ H)
    (T : Over U) (s : Γ(T.left, ⊤))
    (v : T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))))
    (c : T ⟶ (MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj E)))) :
    letI := AddModObj.regular ((MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj E))))
    letI := AddMod.scalarRestriction
      ((MorphismProperty.Over.forget _ _ U).map
        ((relativeSpec U).map ((symmetricAlgebra U).map d).op))
      ((MorphismProperty.Over.forget _ _ U).obj
        ((relativeSpec U).obj (op ((symmetricAlgebra U).obj E))))
    conormalScalePoint E T s (v +ᵥ c) =
      conormalScalePoint H T s v +ᵥ conormalScalePoint E T s c := by
  letI := AddModObj.regular ((MorphismProperty.Over.forget _ _ U).obj
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj E))))
  letI := AddMod.scalarRestriction
    ((MorphismProperty.Over.forget _ _ U).map
      ((relativeSpec U).map ((symmetricAlgebra U).map d).op))
    ((MorphismProperty.Over.forget _ _ U).obj
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj E))))
  haveI := smulVAddDistribClass_relativeSpecSymmetricAlgebra_map d
  have h := TauCeti.CategoryTheory.SMulVAddDistribClass.smul_vadd_distrib
    ((AffineSpace.homAsOverEquiv (n := PUnit.{1}) T).symm (fun _ => s)) v c
  have hsE : ((AffineSpace.homAsOverEquiv (n := PUnit.{1}) T).symm (fun _ => s)) • (v +ᵥ c) =
      conormalScalePoint E T s (v +ᵥ c) := by
    rw [Hom.smul_def, smul_relativeSpecSymmetricAlgebra]
    rfl
  have hsH : ((AffineSpace.homAsOverEquiv (n := PUnit.{1}) T).symm (fun _ => s)) • v =
      conormalScalePoint H T s v := by
    rw [Hom.smul_def, smul_relativeSpecSymmetricAlgebra]
    rfl
  have hsC : ((AffineSpace.homAsOverEquiv (n := PUnit.{1}) T).symm (fun _ => s)) • c =
      conormalScalePoint E T s c := by
    rw [Hom.smul_def, smul_relativeSpecSymmetricAlgebra]
    rfl
  rw [hsE, hsH, hsC] at h
  exact h

end HodgeAtoms.Stack
