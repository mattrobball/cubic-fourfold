module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.«def».analytic_line_linearization
import HodgeAtoms.Nodes.«def».analytic_line_linearization.lift_nonempty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_analytic_pullback_dual.analytic_dual_chern_neg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.hyperplane_analytic_pullback_dual.analytic_pullback_chern_restrict

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- Analytic comparison for a pulled-back line and the dual line: given
algebraic linearizations of `L.dual` and of `j * L` satisfying the evaluation
and seven-factor comparison equations, the continuous fibre lifts exist and
their equivariant first Chern classes satisfy
`c₁ᵀ(j * L) = -j * c₁ᵀ(L.dual)`. -/
@[blueprint "hyperplane_analytic_pullback_dual"]
theorem hyperplaneAnalyticPullbackDual
    {Y Y' : Scheme} (pY : Y ⟶ S) (pY' : Y' ⟶ S)
    [ModObj T (Over.mk pY)] [ModObj T (Over.mk pY')]
    (L : InvertibleSheaf Y')
    (lin : CoherentLinearizationGeneral pY' L.obj)
    (dl : CoherentLinearizationGeneral pY' L.dual.obj)
    (hdual :
      let a := (ModObj.smul (M := T) (X := Over.mk pY')).left
      let q := (snd T (Over.mk pY')).left
      let unit := 𝟙_ ((Over.forget S).obj (T ⊗ Over.mk pY')).Modules
      let dualAt (b : (Over.forget S).obj (T ⊗ Over.mk pY') ⟶ Y') :=
        (Scheme.Modules.pullback b).map (eqToHom (InvertibleSheaf.dual_obj L)) ≫
          ((Scheme.Modules.pullback b).ihomComparison L.obj).app (𝟙_ Y'.Modules) ≫
          (ihom ((Scheme.Modules.pullback b).obj L.obj)).map
            (Scheme.Modules.pullbackObjUnitIso b).hom
      dualAt a ≫ (MonoidalClosed.pre lin.pullbackIso.inv).app unit =
        dl.pullbackIso.hom ≫ dualAt q)
    (j : Y ⟶ Y') (hj : j ≫ pY' = pY)
    (Gj : (T ⊗ Over.mk pY).left ⟶ (T ⊗ Over.mk pY').left)
    (hjA : (ModObj.smul (M := T) (X := Over.mk pY)).left ≫ j =
      Gj ≫ (ModObj.smul (M := T) (X := Over.mk pY')).left)
    (hjQ : Gj ≫ (snd T (Over.mk pY')).left =
      (snd T (Over.mk pY)).left ≫ j)
    (hjF : Gj ≫ (fst T (Over.mk pY')).left =
      (fst T (Over.mk pY)).left)
    (jl : CoherentLinearizationGeneral pY ((InvertibleSheaf.pullback j).obj L).obj)
    (hjl :
      let aY := (ModObj.smul (M := T) (X := Over.mk pY)).left
      let qY := (snd T (Over.mk pY)).left
      let aX := (ModObj.smul (M := T) (X := Over.mk pY')).left
      let qX := (snd T (Over.mk pY')).left
      jl.pullbackIso.hom =
        (Scheme.Modules.pullbackComp aY j).hom.app L.obj ≫
          (Scheme.Modules.pullbackCongr hjA).hom.app L.obj ≫
          (Scheme.Modules.pullbackComp Gj aX).inv.app L.obj ≫
          (Scheme.Modules.pullback Gj).map lin.pullbackIso.hom ≫
          (Scheme.Modules.pullbackComp Gj qX).hom.app L.obj ≫
          (Scheme.Modules.pullbackCongr hjQ).hom.app L.obj ≫
          (Scheme.Modules.pullbackComp qY j).inv.app L.obj)
    (heq :
      letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pY)) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint (Over.mk pY)) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pY')) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint (Over.mk pY')) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      ∀ (t : ℂˣ) (y : ComplexPoint (Over.mk pY)),
        Point.continuousMap (Over.homMk j hj : Over.mk pY ⟶ Over.mk pY') (t • y) =
          t • Point.continuousMap (Over.homMk j hj : Over.mk pY ⟶ Over.mk pY') y) :
    ∃ (aD : AnalyticLineLinearization pY' _ L.dual dl)
      (aH : AnalyticLineLinearization pY _ ((InvertibleSheaf.pullback j).obj L) jl),
      letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pY')) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint (Over.mk pY')) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI := complexPoint_continuousSMul (Over.mk pY')
      letI : MulAction (𝟙_ (Over S) ⟶ T) (ComplexPoint (Over.mk pY)) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint (Over.mk pY)) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI := complexPoint_continuousSMul (Over.mk pY)
      equivariantFirstChernClass (ComplexPoint (Over.mk pY))
          (topologicalLineBundleOnPoints (Over.mk pY)
            ((InvertibleSheaf.pullback j).obj L).obj
            (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible _)).Fiber
          aH.lift aH.lift_one aH.lift_mul aH.lift_continuous =
        -ConcreteCategory.hom (borelRestriction (ModuleCat.of ℂ ℂ)
            (Point.continuousMap (Over.homMk j hj : Over.mk pY ⟶ Over.mk pY')) heq 2)
          (equivariantFirstChernClass (ComplexPoint (Over.mk pY'))
            (topologicalLineBundleOnPoints (Over.mk pY') L.dual.obj
              (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible _)).Fiber
            aD.lift aD.lift_one aD.lift_mul aD.lift_continuous) := by
  obtain ⟨aL⟩ := analyticLineLinearization_nonempty pY' inferInstance L lin
  obtain ⟨aD⟩ := analyticLineLinearization_nonempty pY' inferInstance L.dual dl
  obtain ⟨aH⟩ := analyticLineLinearization_nonempty pY inferInstance
    ((InvertibleSheaf.pullback j).obj L) jl
  have hpull := analyticPullbackChern_restrict pY pY' L lin j hj Gj hjA hjQ hjF jl hjl heq aL aH
  have hneg := analyticDualChern_neg pY' L lin dl hdual aL aD
  refine ⟨aD, aH, hpull.trans ?_⟩
  rw [hneg, map_neg, neg_neg]

end HodgeAtoms
