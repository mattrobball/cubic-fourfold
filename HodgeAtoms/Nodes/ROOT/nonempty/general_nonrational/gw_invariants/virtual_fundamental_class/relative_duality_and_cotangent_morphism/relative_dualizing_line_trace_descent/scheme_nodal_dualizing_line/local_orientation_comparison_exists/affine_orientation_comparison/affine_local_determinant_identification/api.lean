module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_identification
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line.api

public section

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory

universe u

/-- Composing the two factor identifications in `affineLocalDeterminantIdentification`
with isomorphisms `u0` and `u1` composes the induced identification with
`tensorIso u0 (precomposition with u1.symm)`. -/
theorem HodgeAtoms.affineLocalDeterminantIdentification_congr
    {S W P X : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (d : ℕ)
    (hsmooth : SmoothOfRelativeDimension d p) (hd : 1 ≤ d)
    (hi : HodgeAtoms.IsRegularClosedImmersion i)
    (hconormalRank : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧ Nonempty
        (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅
          ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
    (f : X ⟶ W) [Flat f] (D' C' D'' C'' : X.Modules) :
    letI : IsClosedImmersion i := hi.1
    let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv S.sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules := (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
    let D := (SheafOfModules.exteriorPower W.sheaf d).obj ((Scheme.Modules.pullback i).obj Ω)
    ∀ [D.IsQuasicoherent] (eD : (Scheme.Modules.pullback f).obj D ≅ D')
      (eC : (Scheme.Modules.pullback f).obj ((SheafOfModules.exteriorPower W.sheaf (d - 1)).obj i.conormal.obj) ≅ C')
      (u0 : D' ≅ D'') (u1 : C' ≅ C''),
    HodgeAtoms.affineLocalDeterminantIdentification p i d hsmooth hd hi hconormalRank f D'' C'' (eD ≪≫ u0) (eC ≪≫ u1) =
      HodgeAtoms.affineLocalDeterminantIdentification p i d hsmooth hd hi hconormalRank f D' C' eD eC ≪≫
        MonoidalCategory.tensorIso u0 ((MonoidalClosed.internalHom.mapIso u1.symm.op).app (𝟙_ X.Modules)) := by
  intro α Ω D _ eD eC u0 u1
  have hDual : (MonoidalClosed.internalHom.mapIso (eC ≪≫ u1).symm.op).app (𝟙_ X.Modules) =
      (MonoidalClosed.internalHom.mapIso eC.symm.op).app (𝟙_ X.Modules) ≪≫
        (MonoidalClosed.internalHom.mapIso u1.symm.op).app (𝟙_ X.Modules) := by
    simp only [Iso.trans_symm, Iso.op_trans, Functor.mapIso_trans]
    rfl
  unfold HodgeAtoms.affineLocalDeterminantIdentification
  dsimp only
  apply Iso.ext
  have hDualHom := congrArg Iso.hom hDual
  simp only [Iso.trans_hom] at hDualHom
  simp only [Iso.trans_hom, MonoidalCategory.tensorIso_hom, Category.assoc]
  erw [Iso.trans_hom, Iso.trans_hom, hDualHom, MonoidalCategory.tensorIso_hom]
  simp only [MonoidalCategory.tensorHom_comp_tensorHom, Category.assoc]
  rfl

/-- The unfolded form of `affineLocalDeterminantIdentification`: pullback of the
local determinant line identification, followed by the pullback tensor comparison
and the tensor product of the two factor identifications. -/
theorem HodgeAtoms.affineLocalDeterminantIdentification_eq
    {S W P X : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (d : ℕ)
    (hsmooth : SmoothOfRelativeDimension d p) (hd : 1 ≤ d)
    (hi : HodgeAtoms.IsRegularClosedImmersion i)
    (hconormalRank : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧ Nonempty
        (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅
          ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
    (f : X ⟶ W) [Flat f] (D' C' : X.Modules) :
    letI : IsClosedImmersion i := hi.1
    let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
        S.sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules :=
      (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
    let D := (SheafOfModules.exteriorPower W.sheaf d).obj ((Scheme.Modules.pullback i).obj Ω)
    let C := (SheafOfModules.exteriorPower W.sheaf (d - 1)).obj i.conormal.obj
    ∀ [D.IsQuasicoherent] [C.IsQuasicoherent] [C.IsFinitePresentation]
      (eD : (Scheme.Modules.pullback f).obj D ≅ D')
      (eC : (Scheme.Modules.pullback f).obj C ≅ C'),
    letI : Closed (show W.Modules from C) := inferInstance
    letI : Closed (show X.Modules from (Scheme.Modules.pullback f).obj C) := inferInstance
    let eDual : (Scheme.Modules.pullback f).obj ((ihom C).obj (𝟙_ W.Modules)) ≅
        (ihom C').obj (𝟙_ X.Modules) :=
      @asIso _ _ _ _ (((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules))
          (f.isIso_pullback_ihomComparison_app C (𝟙_ W.Modules)) ≪≫
        (ihom ((Scheme.Modules.pullback f).obj C)).mapIso
          (Scheme.Modules.pullbackObjUnitIso f) ≪≫
        (MonoidalClosed.internalHom.mapIso eC.symm.op).app (𝟙_ X.Modules)
    HodgeAtoms.affineLocalDeterminantIdentification p i d hsmooth hd hi hconormalRank f D' C' eD eC =
      (Scheme.Modules.pullback f).mapIso
          (eqToIso (HodgeAtoms.localDeterminantLine_eq p i d hsmooth hd hi hconormalRank)) ≪≫
        @asIso _ _ _ _ (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) D
          ((ihom C).obj (𝟙_ W.Modules))) (Scheme.Modules.isIso_pullback_δ f D _) ≪≫
        MonoidalCategory.tensorIso eD eDual := by
  intro α Ω D C _ _ _ eD eC
  unfold HodgeAtoms.affineLocalDeterminantIdentification
  dsimp only
