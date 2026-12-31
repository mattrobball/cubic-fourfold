module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.transfer_generator.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.diagonal_homology_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_map_cycle_value
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack.CotangentLocal

universe u

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {A B : Sheaf J CommRingCat.{u + 1}} {A' B' : Sheaf K CommRingCat.{u + 1}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
  (a : (ringedInverseImage g.geometric).obj A ⟶ A')
  (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')


  [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))]
  [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B'))]

set_option backward.isDefEq.respectTransparency false in
/-- The degree zero transfer carries the difference of two pulled back
generators to the corresponding difference in the target. -/
theorem transferGeneratorDifference {V : C} {U : D}
    (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (b : B.obj.obj (op V)) :
    let e := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv
    let e' := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap φ')).extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv
    let f := (cotangentTransferComplexMap φ φ' g a comm).f 0
    (f.val.app (op U)).hom (modulePullbackPointValue g _ p
      (e.val.app (op V) (cotangentSheafGenerator φ 0 V (MvPolynomial.X b) -
        cotangentSheafGenerator φ 0 V (MvPolynomial.X (0 : B.obj.obj (op V)))))) =
      e'.val.app (op U) (cotangentSheafGenerator φ' 0 U
        (MvPolynomial.X (cotangentPulledBackRingSections g.geometric g.structureMap p b)) -
        cotangentSheafGenerator φ' 0 U (MvPolynomial.X (0 : B'.obj.obj (op U)))) := by
  intro e e' f
  let r := cotangentPulledBackRingSections g.geometric g.structureMap p
  have val (x : B.obj.obj (op V)) :
      (f.val.app (op U)).hom (modulePullbackPointValue g _ p
        (e.val.app (op V) (cotangentSheafGenerator φ 0 V (MvPolynomial.X x)))) =
      e'.val.app (op U) (cotangentSheafGenerator φ' 0 U (MvPolynomial.X (r x))) := by
    have hf := cotangentTransferComplexMap_degree φ φ' g a comm 0
    dsimp only at hf
    change f = _ at hf
    rw [hf]
    refine (transpose_conjugate_value g
      (((AlgebraicTopology.alternatingFaceMapComplex _).obj
        (cotangentSimplicialModuleOfSheafMap.{u + 1} φ)).extendXIso
          ComplexShape.embeddingDownNat (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl))
      (((AlgebraicTopology.alternatingFaceMapComplex _).obj
        (cotangentSimplicialModuleOfSheafMap.{u + 1} φ')).extendXIso
          ComplexShape.embeddingDownNat (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)) _ p _
            (cotangentSheafGenerator φ 0 V (MvPolynomial.X x)) rfl).trans ?_
    exact congrArg _ (simplicialMap_generator_value φ φ' g a comm p x)

  have h := val 0
  rw [map_zero] at h
  simp only [map_sub]
  apply eq_sub_iff_add_eq.mpr
  rw [← val b, ← h, ← map_add, ← (modulePullbackPointValue_linear g _ p).1, sub_add_cancel]
end HodgeAtoms.Stack.CotangentLocal
