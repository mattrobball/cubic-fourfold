module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_faces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.face_class

public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
universe w

/-- Above a relation and zero, lift any two degree-zero representatives
to the right tower. Every compatible comparison carries their differential
difference to the normalized conormal element modulo boundaries. -/
theorem towerConormalGenerator_faces
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A P R : Sheaf J CommRingCat.{w}} (a : A ⟶ P) (b : P ⟶ R)
    (V : C) (s : P.obj.obj (op V)) (hs : b.hom.app (op V) s = 0) :
    let Y := towerStages a.hom b.hom
    let Z := presheafCotangentAugmentedStages b.hom
    let n₀ := op (SimplexCategory.mk 0)
    let n₁ := op (SimplexCategory.mk 1)
    let j := (Y.obj n₀).left.hom.right.app (op V)
    let aug := (Y.obj n₀).hom.left.right.app (op V)
    let f (i : Fin 2) := (Y.map (SimplexCategory.δ i).op).left.right.right.app (op V)
    let K := (AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap b)
    let L := cotangentCochainComplexOfSheafMap b
    let e := (K.extendXIso ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv
    ∀ (x y : (Y.obj n₀).left.left.right.obj (op V)), aug x = s → aug y = 0 →
    ∃ (u v : (Y.obj n₁).left.right.right.obj (op V)),
      f 0 u = j x ∧ f 0 v = j y ∧ f 1 u = f 1 v ∧
      ∀ ψ : ∀ n, (Y.obj n).left.right.right ⟶ (Z.obj n).left.right,
      (∀ {n m} (θ : n ⟶ m), (Y.map θ).left.right.right ≫ ψ m = ψ n ≫ (Z.map θ).left.right) →
      (∀ n, (Y.obj n).left.hom.right ≫ ψ n = (Y.obj n).hom.left.right ≫ (Z.obj n).left.hom) →
      (e ≫ L.pOpcycles (-1)).val.app (op V)
        (cotangentSheafGenerator b 1 V ((ψ n₁).app (op V) u) -
          cotangentSheafGenerator b 1 V ((ψ n₁).app (op V) v)) =
        (L.pOpcycles (-1)).val.app (op V) (cotangentConormalCycleValue b V s) := by
  intro Y Z n₀ n₁ j aug f K L e x y hx hy
  have h (t : (Y.obj n₀).left.left.right.obj (op V)) :
      (Y.obj n₀).hom.right.right.app (op V) (j t) = b.hom.app (op V) (aug t) := by
    exact congrArg (fun m => m.right.app (op V) t) ((Y.obj n₀).hom.w).symm
  obtain ⟨u, v, hu, hv, huv⟩ := towerStage_lift_faces a.hom b.hom V (j x) (j y)
    (by change (Y.obj n₀).hom.right.right.app (op V) (j x) =
          (Y.obj n₀).hom.right.right.app (op V) (j y)
        rw [h, h, hx, hy, hs, map_zero])
  refine ⟨u, v, hu, hv, huv, ?_⟩
  intro ψ hn hc
  have hn' (i : Fin 2) (t : (Y.obj n₁).left.right.right.obj (op V)) :
      (Z.map (SimplexCategory.δ i).op).left.right.app (op V) ((ψ n₁).app (op V) t) =
        (ψ n₀).app (op V) (f i t) :=
    congrArg (fun m => m.app (op V) t) (hn (SimplexCategory.δ i).op).symm
  have hc' (t : (Y.obj n₀).left.left.right.obj (op V)) :
      (ψ n₀).app (op V) (j t) = (Z.obj n₀).left.hom.app (op V) (aug t) :=
    congrArg (fun m => m.app (op V) t) (hc n₀)
  change f 0 u = j x at hu
  change f 0 v = j y at hv
  change f 1 u = f 1 v at huv
  refine cotangentGenerator_eq_of_faces b V s _ _ ?_ ?_ ?_
  · exact (hn' 0 u).trans ((congrArg ((ψ n₀).app (op V)) hu).trans
      ((hc' x).trans (congrArg ((Z.obj n₀).left.hom.app (op V)) hx)))
  · exact (hn' 0 v).trans ((congrArg ((ψ n₀).app (op V)) hv).trans
      ((hc' y).trans (congrArg ((Z.obj n₀).left.hom.app (op V)) hy)))
  · exact (hn' 1 u).trans ((congrArg ((ψ n₀).app (op V)) huv).trans (hn' 1 v).symm)

end HodgeAtoms.Stack
