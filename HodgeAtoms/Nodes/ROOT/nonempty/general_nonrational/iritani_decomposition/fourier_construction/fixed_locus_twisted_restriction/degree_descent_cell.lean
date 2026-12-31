module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.degree_cap_normalized
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixing_cell_congr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.change_descent_cells
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.QRR
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open scoped TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

open Finset
open scoped Classical

open AlgebraicTopology.Singular Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

local notation "Laur" => LaurentPolynomial ℂ
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b


local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Change the fixing cell to the explicit degree slice in a descent comparison. -/
theorem degreeDescentCell
    (Y : SmoothProjectiveComplexVariety) [ModObj (T').X Y.over]
    (hT : IsSplitTorusOver T') (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (F : FppfSliceStack S) :
    let U := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    let X := U.stack
    let A := U.action
    letI := degreeStableMapProperty_isClosed Y n β
    let X₁ : FppfSliceStack S :=
      ⟨(degreeStableMapProperty Y n β).fullsubcategory,
        HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β,
        HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β⟩


    let M := stableMapDMRealization Y n β
    let act := (torusStableMapPostcompositionAction Y T' hT n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T' M U.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T' base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let hX := U.isDM.1
    let hTX := hGX
    ∀ (hF : IsSeparatedDMFiniteType (OnBase F))
      (α : (trivialCoherentAction (yonedaGrp.obj T') F.val).action ⟶ A.action)
    (actS : DmStackGroupAction (G := (T').X) base.X base.toBase)
      (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (T').X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m U.isDM.1 hS hGX hGS
        (inferInstance : Flat (T').X.hom)),

    let K := E.E
    ∀ θ : Cell((groupSchemeActionProduct (T').X (OnBase X)).X, (OnBase X).X;
        (coherentActionMorphism A).left, act.smul),
      ∀ desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (G(ℂ,1)).X hF.1
        (trivialDmStackGroupAction (G(ℂ,1)) F)
        ((dmStackDerivedPullback (coherentActionUnderlyingMap (T') F
          (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X₁ A α).left hX hF.1).obj K)
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _),
      IsChangeGroupDescent (G := G(ℂ,1)) (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom F X₁
        (coherentActionUnderlyingMap (T') F
          (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X₁ A α) act
        (coherentFixingCell (T') F X A α) θ hX hF.1 hTX
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1) K
        E.sourceDescent.descentIso desc.descentIso →
      IsChangeGroupDescent (G := G(ℂ,1)) (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom F X₁
        (coherentActionUnderlyingMap (T') F
          (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X₁ A α) act
        (coherentFixingCell (T') F X₁ A α) θ hX hF.1 hTX
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1) K
        E.sourceDescent.descentIso desc.descentIso := by
  intro U X A X₁ M act base hS hGX hGS hX hTX hF α actS hs m E K θ desc hd

  exact changeGroupDescent_cells (G := G(ℂ,1)) («T» := T')
    (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom F X₁
    (coherentActionUnderlyingMap (T') F
      (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X₁ A α) act
    (aX := (coherentActionMorphism (X := X) A).left)
    (coherentFixingCell (T') F X A α) θ
    (bX := (coherentActionMorphism (X := X₁) A).left)
    (coherentFixingCell (T') F X₁ A α) θ hX hF.1 hTX
    (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1) K
    (δ := E.sourceDescent.descentIso) (δ₂ := desc.descentIso)
    rfl (bigJFixed_fixingCell_congr T' F X X₁ A A α α rfl HEq.rfl HEq.rfl) HEq.rfl hd

end HodgeAtoms.BigJAssembly
