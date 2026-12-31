module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_rational_section
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.nfold_congr_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.nfold_pullback_diag
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.rep_helpers
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.rhs_apply
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.of_pointwise
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedAlgebraPushforward.BilinearMultiplication
import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalExteriorPushforward

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms.Stack

universe u

section Proof

attribute [local irreducible] CategoryTheory.Sheaf.modulePullback
  SheafOfModules.pullback SheafOfModules.pushforward CategoryTheory.Sheaf.moduleInverseImage

/-- Pointwise section identity on explicit tensor-power representatives for a comparison
isomorphism `ψ` satisfying the pullback-unit diagonal compatibility `hψ`. -/
private theorem rationalSectionPullback_tensorPower_pointwise
    {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (k : ℕ)
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' A))
    (ψ : (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing X.toSchPseudofunctor)
          ((CategoryTheory.Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
              (structureSheafCommRing X.toSchPseudofunctor)
              (inducedEtaleRingedToposMorphism φ hY hX)).obj
            ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj L)) k).1 ≅
        (CategoryTheory.Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
            (structureSheafCommRing X.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism φ hY hX)).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing Y.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj L) k).1)
    (hψ :
      let R := structureSheafCommRing Y.toSchPseudofunctor
      let S := structureSheafCommRing X.toSchPseudofunctor
      let ρ := inducedEtaleRingedToposMorphism φ hY hX
      let F := CategoryTheory.Sheaf.modulePullback R S ρ
      let underR := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
        sheafCompose (etaleTopology Y.toSchPseudofunctor) (CategoryTheory.forget AddCommGrpCat.{u + 1})
      let underS := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf S) ⋙
        sheafCompose (etaleTopology X.toSchPseudofunctor) (CategoryTheory.forget AddCommGrpCat.{u + 1})
      let M := (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj L
      ∀ {T : Sheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))}
        (g : T ⟶ underR.obj M)
        {P' : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf R)}
        (θ : (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).1 ⟶ P'),
        ρ.geometric.L.map (g ≫ nFoldDiagSheaf R M k ≫ underR.map θ) ≫
          CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ P' =
        ρ.geometric.L.map g ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ M ≫
          nFoldDiagSheaf S (F.obj M) k ≫ underS.map (ψ.hom ≫ F.map θ))
    (r : rationalSectionRepresentative Y L) :
    let R := structureSheafCommRing Y.toSchPseudofunctor
    let S := structureSheafCommRing X.toSchPseudofunctor
    let ρ := inducedEtaleRingedToposMorphism φ hY hX
    let F := CategoryTheory.Sheaf.modulePullback R S ρ
    let M := (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj L
    let FM := F.obj M
    let P_Y := (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).1
    let eX := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      (structureSheafComparison X).hom (structureSheafComparison X).inv
      (structureSheafComparison X).hom_inv_id FM
    let eY := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      (structureSheafComparison Y).hom (structureSheafComparison Y).inv
      (structureSheafComparison Y).hom_inv_id P_Y
    let ι := (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).mapIso
      (nFoldCongrIso S eX k ≪≫ ψ ≪≫ F.mapIso eY.symm)
    let rPow' : rationalSectionRepresentative Y _ := ⟨r.1, explicitTensorPowerSections L k r⟩
    let rp := rationalSectionRepresentative.pullback φ hX hY L fPts hfPts hfPtsEq hPullDense r
    let rpPow' : rationalSectionRepresentative X _ :=
      ⟨rp.1, explicitTensorPowerSections (rationalSectionPullbackTarget φ hX hY L) k rp⟩
    ∀ (W : (denseOpenEtaleSubcategory X rp.1)ᵒᵖ),
      (rationalSectionRepresentative.pullback φ hX hY _ fPts hfPts hfPtsEq hPullDense rPow').2.1
          (op W.unop) =
        (ι.hom.val.app (op W.unop.1)).hom (rpPow'.2.1 (op W.unop)) := by
  dsimp only
  intro W
  let R := structureSheafCommRing Y.toSchPseudofunctor
  let S := structureSheafCommRing X.toSchPseudofunctor
  let ρ := inducedEtaleRingedToposMorphism φ hY hX
  let F := CategoryTheory.Sheaf.modulePullback R S ρ
  let underS := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf S) ⋙
    sheafCompose (etaleTopology X.toSchPseudofunctor) (CategoryTheory.forget AddCommGrpCat.{u + 1})
  let M : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf R) :=
    (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj L
  let FM : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf S) := F.obj M
  let P_Y := (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).1
  let eX := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
    (structureSheafComparison X).hom (structureSheafComparison X).inv
    (structureSheafComparison X).hom_inv_id FM
  let eY := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
    (structureSheafComparison Y).hom (structureSheafComparison Y).inv
    (structureSheafComparison Y).hom_inv_id P_Y
  let ι := (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).mapIso
    (nFoldCongrIso S eX k ≪≫ ψ ≪≫ F.mapIso eY.symm)
  let rPow' : rationalSectionRepresentative Y _ := ⟨r.1, explicitTensorPowerSections L k r⟩
  let rp := rationalSectionRepresentative.pullback φ hX hY L fPts hfPts hfPtsEq hPullDense r
  let rpPow' : rationalSectionRepresentative X _ :=
    ⟨rp.1, explicitTensorPowerSections (rationalSectionPullbackTarget φ hX hY L) k rp⟩
  set w := op W.unop.1
  let HW := Classical.choice (inverseImage_denseOpenSubterminal_unique φ hX hY fPts hfPtsEq
    r.1.1 r.1.2.1 W.unop.1 W.unop.2)
  let P_Y' : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf R) :=
    (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj P_Y)
  have hComm :
      ρ.geometric.L.map (rationalSectionRepresentative.toSheafHom hY _ rPow') ≫
        CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ P_Y' =
      ρ.geometric.L.map (rationalSectionRepresentative.toSheafHom hY L r) ≫
        CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ M ≫ nFoldDiagSheaf S FM k ≫
        underS.map (ψ.hom ≫ F.map eY.inv) :=
    (congrArg (fun m => ρ.geometric.L.map m ≫
        CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ P_Y')
      (toSheafHom_explicitTensorPowerRep hY L k r)).trans
      (hψ (rationalSectionRepresentative.toSheafHom hY L r) eY.inv)
  have hCommW := ConcreteCategory.congr_hom (CC := fun T => T)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hComm) w) HW.default
  have hLHSW :
      ((rationalSectionRepresentative.pullback φ hX hY _ fPts hfPts hfPtsEq hPullDense rPow').2.1
        (op W.unop)) =
      ((ρ.geometric.L.map (rationalSectionRepresentative.toSheafHom hY _ rPow') ≫
        CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ P_Y').hom.app w) HW.default := by
    rw [Stacks.Sheaves.GradedAlgebraPushforward.sheaf_comp_apply]
    exact rationalSectionRepresentative_pullback_apply φ hX hY _ fPts hfPts hfPtsEq hPullDense
      rPow' (op W.unop) HW.default
  have hRHSW :
      (ι.hom.val.app w).hom (rpPow'.2.1 (op W.unop)) =
      ((ρ.geometric.L.map (rationalSectionRepresentative.toSheafHom hY L r) ≫
        CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ M ≫ nFoldDiagSheaf S FM k ≫
        underS.map (ψ.hom ≫ F.map eY.inv)).hom.app w)
        HW.default := by
    have hsec := rationalSectionRepresentative_pullback_apply φ hX hY L fPts hfPts hfPtsEq
      hPullDense r (op W.unop) HW.default
    have hstep := rhs_nFoldCongr_comp_apply S (structureSheafComparison X) k ψ
      (F.mapIso eY.symm)
      (ρ.geometric.L.map (rationalSectionRepresentative.toSheafHom hY L r))
      (CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ M) w HW.default
      (rp.2.1 (op W.unop)) hsec
    rw [Functor.mapIso_hom, Iso.symm_hom] at hstep
    exact (congrArg (ι.hom.val.app w).hom
      (explicitTensorPowerSections_val_apply (rationalSectionPullbackTarget φ hX hY L) k rp
        (op W.unop))).trans hstep
  exact hLHSW.trans (hCommW.trans hRHSW.symm)

/-- Pullback of rational sections commutes with pure tensor powers, up to the canonical
isomorphism between the pullback of a tensor power and the tensor power of the pullback. -/
@[blueprint "rational_section_pullback_tensor_power"]
theorem rationalSectionPullback_tensorPowerRationalSection
    {X Y : StackInGroupoids.{u}}
    (φ : StackInGroupoids.Hom X Y) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (k : ℕ)
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' A))
    (s : rationalSection Y L) :
    ∃ ι : ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison X).inv).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing X.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison X).hom).obj
              (rationalSectionPullbackTarget φ hX hY L)) k).1) ≅
      rationalSectionPullbackTarget φ hX hY
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison Y).inv).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing Y.toSchPseudofunctor)
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison Y).hom).obj L) k).1),
    rationalSectionPullback φ hX hY _ fPts hfPts hfPtsEq hPullDense
        (tensorPowerRationalSection L k s) =
      rationalSectionMapIso ι
        (tensorPowerRationalSection (rationalSectionPullbackTarget φ hX hY L) k
          (rationalSectionPullback φ hX hY L fPts hfPts hfPtsEq hPullDense s)) := by
  let R := structureSheafCommRing Y.toSchPseudofunctor
  let S := structureSheafCommRing X.toSchPseudofunctor
  let ρ := inducedEtaleRingedToposMorphism φ hY hX
  let F := CategoryTheory.Sheaf.modulePullback R S ρ
  let M : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf R) :=
    (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom).obj L
  let FM : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf S) := F.obj M
  let P_Y := (TauCeti.SheafOfModules.nFoldSheafTensorPower R M k).1
  let eX := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
    (structureSheafComparison X).hom (structureSheafComparison X).inv
    (structureSheafComparison X).hom_inv_id FM
  let eY := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
    (structureSheafComparison Y).hom (structureSheafComparison Y).inv
    (structureSheafComparison Y).hom_inv_id P_Y
  obtain ⟨ψ, hψ⟩ := exists_nFoldPullbackIso_diag_pullbackUnit_comp R S ρ M k
  let ι := (SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv).mapIso
    (nFoldCongrIso S eX k ≪≫ ψ ≪≫ F.mapIso eY.symm)
  exact ⟨ι, rationalSectionPullback_tensorPower_of_pointwise φ hX hY L k fPts hfPts hfPtsEq
    hPullDense ι (rationalSectionPullback_tensorPower_pointwise φ hX hY L k fPts hfPts hfPtsEq
      hPullDense ψ hψ) s⟩

end Proof

end HodgeAtoms.Stack
