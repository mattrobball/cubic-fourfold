module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.prism_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.prism_value
public noncomputable section
open CategoryTheory Opposite AlgebraicTopology
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w
variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
open PresheafCotangent CocycleSections

/-- A zigzag of polynomial homotopies gives a single cochain homotopy with
the prescribed value on every degree-zero differential generator. -/
theorem exists_cotangentHomotopy_generator {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    (S : SimplicialObject (Over (Under.mk (Sheaf.homEquiv φ)))) :
    let T := presheafCotangentAugmentedStages (Sheaf.homEquiv φ)
    let F := augmentedDifferentials (Sheaf.homEquiv φ)
    let K := (alternatingFaceMapComplex _).obj (cotangentSimplicialModuleOfSheafMap φ)
    let L := cotangentCochainComplexOfSheafMap φ
    let e := (K.extendXIso ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv
    let γ := e ≫ L.pOpcycles (-1)
    let n := op (SimplexCategory.mk 0)
    ∀ (f g : S ⟶ T),
    Relation.EqvGen (fun f g => Nonempty (SimplicialObject.Homotopy f g)) f g →
    ∃ t : Homotopy ((towerCochainFunctor B).map (Functor.whiskerRight f F))
        ((towerCochainFunctor B).map (Functor.whiskerRight g F)),
    ∀ (V : C) (x : (S.obj n).left.right.obj (op V)),
      (L.pOpcycles (-1)).val.app (op V)
        ((t.hom 0 (-1)).val.app (op V)
          ((towerCochainSection B (S ⋙ F) 0).app (op V) (generator (S.obj n) (op V) x))) =
      cocycleValue γ V (MvPolynomial.X ((f.app n).left.right.app (op V) x)) -
      cocycleValue γ V (MvPolynomial.X ((g.app n).left.right.app (op V) x)) := by
  intro T F K L e γ n f g hp
  let N := T ⋙ F
  let Z := ∀ V : C, (S.obj n).left.right.obj (op V) → (L.opcycles (-1)).val.obj (op V)
  let P : (S ⟶ T) → Z := fun j V x =>
    cocycleValue γ V (MvPolynomial.X ((j.app n).left.right.app (op V) x))
  let v : (((towerCochainFunctor B).obj (S ⋙ F)).X 0 ⟶
      ((towerCochainFunctor B).obj N).X (-1)) →+ Z :=
    { toFun := fun z V x => (L.pOpcycles (-1)).val.app (op V)
        (z.val.app (op V)
          ((towerCochainSection B (S ⋙ F) 0).app (op V) (generator (S.obj n) (op V) x)))
      map_zero' := by
        funext V x
        exact map_zero ((L.pOpcycles (-1)).val.app (op V)).hom
      map_add' := by
        intro a b
        funext V x
        exact map_add ((L.pOpcycles (-1)).val.app (op V)).hom _ _ }
  obtain ⟨t, ht⟩ := exists_towerCochainHomotopy_of_potential B F P v (by
    intro i j H z hz
    funext V x
    refine Eq.trans ?_ (cotangentPrism_value φ S H V x)
    exact congrArg ((L.pOpcycles (-1)).val.app (op V))
      (congrArg (fun m => m.app (op V) (generator (S.obj n) (op V) x)) hz)) f g hp
  exact ⟨t, fun V x => congrFun (congrFun ht V) x⟩
end HodgeAtoms.Stack
