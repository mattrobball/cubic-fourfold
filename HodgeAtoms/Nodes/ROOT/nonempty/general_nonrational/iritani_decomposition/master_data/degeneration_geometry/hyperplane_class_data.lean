module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».analytic_line_linearization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.Concepts.EquivariantFirstChernClass
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
public import TauCeti.CategoryTheory.Sites.CommRingCat

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "," e "]" =>
  ((Over.homMk (I).subschemeι rfl :
    Over.mk ((I).subschemeι ≫ (X).hom) ⟶ X) ⊗ₘ e).left.ker
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Wbl[" X "," I "]" => Bl[X ⊗ Pline, masterBlowupCentre X I]
local notation "E[" X "," I "]" => (masterBlowupCentre X I).exceptionalDivisor
local notation "D[" X "," I "]" =>
  Over.mk ((I).exceptionalDivisor.subschemeι ≫ (Bl[X,I]).hom)
local notation "D̂[" X "," I "]" =>
  Over.mk ((E[X,I]).subschemeι ≫ (masterBlowupCentre X I).blowUpπ ≫ (X ⊗ Pline).hom)

set_option maxHeartbeats 1200000 in
/-- The ordinary and Borel exceptional hyperplane classes for a single complex realization of
the degeneration. The linearization of the exceptional ideal respects its inclusion in the
structure sheaf. The hyperplane and divisor line linearizations are its restriction and
dual, respectively. -/
@[blueprint "degeneration_hyperplane_class_data"]
structure DegenerationHyperplaneClasses {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) where
  /-- The linearization of the exceptional ideal on the deformation blowup. -/
  idealLinearization :
    let act : ModObj (Grp.X T) Wbl[X,I] :=
      letI := g.action
      letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
    @CoherentLinearizationGeneral S (Grp.X T) inferInstance (Wbl[X,I]).left (Wbl[X,I]).hom act
      g.deformationCartier.toInvertibleSheaf.obj
  idealLinearization_inclusion :
    let act : ModObj (Grp.X T) Wbl[X,I] :=
      letI := g.action
      letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
    letI := act
    let a := (ModObj.smul (M := (T).X) (X := Wbl[X,I])).left
    let q := (snd (T).X Wbl[X,I]).left
    let i : g.deformationCartier.toInvertibleSheaf.obj ⟶ 𝟙_ (Wbl[X,I]).left.Modules :=
      eqToHom g.deformationCartier.toInvertibleSheaf_obj ≫ (E[X,I]).sheafι
    let idealIso := @CoherentLinearizationGeneral.pullbackIso _ _ _ _ _ act _ idealLinearization
    idealIso.hom ≫ (Scheme.Modules.pullback q).map i ≫
        (Scheme.Modules.pullbackObjUnitIso q).hom =
      (Scheme.Modules.pullback a).map i ≫ (Scheme.Modules.pullbackObjUnitIso a).hom
  divisorLinearization :
    let act : ModObj (Grp.X T) Wbl[X,I] :=
      letI := g.action
      letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
    @CoherentLinearizationGeneral S (Grp.X T) inferInstance (Wbl[X,I]).left (Wbl[X,I]).hom act
      g.deformationCartier.toInvertibleSheaf.dual.obj
  divisorLinearization_dual :
    let act : ModObj (Grp.X T) Wbl[X,I] :=
      letI := g.action
      letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
    letI := act
    let a := (ModObj.smul (M := (T).X) (X := Wbl[X,I])).left
    let q := (snd (T).X Wbl[X,I]).left
    let L := g.deformationCartier.toInvertibleSheaf
    let unit := 𝟙_ ((T).X ⊗ Wbl[X,I]).left.Modules
    let dualAt (b : ((T).X ⊗ Wbl[X,I]).left ⟶ (Wbl[X,I]).left) :=
      (Scheme.Modules.pullback b).map (eqToHom (InvertibleSheaf.dual_obj L)) ≫
        ((AlgebraicGeometry.Scheme.Modules.pullback b).ihomComparison L.obj).app (𝟙_ (Wbl[X,I]).left.Modules) ≫
        (ihom ((Scheme.Modules.pullback b).obj L.obj)).map
          (Scheme.Modules.pullbackObjUnitIso b).hom
    let idealIso := @CoherentLinearizationGeneral.pullbackIso _ _ _ _ _ act _ idealLinearization
    let divisorIso := @CoherentLinearizationGeneral.pullbackIso _ _ _ _ _ act _ divisorLinearization
    dualAt a ≫ (MonoidalClosed.pre idealIso.inv).app unit = divisorIso.hom ≫ dualAt q
  hyperplaneLinearization :
    let O1 := (InvertibleSheaf.pullback (E[X,I]).subschemeι).obj
      g.deformationCartier.toInvertibleSheaf
    @CoherentLinearizationGeneral S (Grp.X T) inferInstance (D̂[X,I]).left (D̂[X,I]).hom g.exceptionalAction O1.obj
  hyperplaneLinearization_pullback :
    let act : ModObj (Grp.X T) Wbl[X,I] :=
      letI := g.action
      letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
    letI := act
    letI := g.exceptionalAction
    let aW := (ModObj.smul (M := (T).X) (X := Wbl[X,I])).left
    let qW := (snd (T).X Wbl[X,I]).left
    let aD := (ModObj.smul (M := (T).X) (X := D̂[X,I])).left
    let qD := (snd (T).X D̂[X,I]).left
    let j := (E[X,I]).subschemeι
    let jOver : D̂[X,I] ⟶ Wbl[X,I] := Over.homMk j rfl
    let tj := ((T).X ◁ jOver).left
    let L := g.deformationCartier.toInvertibleSheaf.obj
    ∃ (ha : aD ≫ j = tj ≫ aW) (hq : qD ≫ j = tj ≫ qW),
      let hyperplaneIso := @CoherentLinearizationGeneral.pullbackIso _ _ _ _ _
        g.exceptionalAction _ hyperplaneLinearization
      let idealIso := @CoherentLinearizationGeneral.pullbackIso _ _ _ _ _ act _ idealLinearization
      hyperplaneIso.hom =
        (Scheme.Modules.pullbackComp aD j).hom.app L ≫
          (Scheme.Modules.pullbackCongr ha).hom.app L ≫
          (Scheme.Modules.pullbackComp tj aW).inv.app L ≫
          (Scheme.Modules.pullback tj).map idealIso.hom ≫
          (Scheme.Modules.pullbackComp tj qW).hom.app L ≫
          (Scheme.Modules.pullbackCongr hq.symm).hom.app L ≫
          (Scheme.Modules.pullbackComp qD j).inv.app L
  analyticDivisor :
    let act : ModObj (Grp.X T) Wbl[X,I] :=
      letI := g.action
      letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
    @AnalyticLineLinearization (Wbl[X,I]).left (Wbl[X,I]).hom act
      g.deformationCartier.toInvertibleSheaf.dual divisorLinearization
  analyticHyperplane :
    let O1 := (InvertibleSheaf.pullback (E[X,I]).subschemeι).obj
      g.deformationCartier.toInvertibleSheaf
    @AnalyticLineLinearization (D̂[X,I]).left (D̂[X,I]).hom g.exceptionalAction O1
      hyperplaneLinearization
  analyticInclusion_equivariant :
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    let j : D̂[X,I] ⟶ W[X,I] := masterBlowupExceptionalι X I
    ∀ (t : ℂˣ) (y : ComplexPoint D̂[X,I]), Point.continuousMap j (t • y) =
      t • Point.continuousMap j y
  ordinaryAmbientDimension : ℕ
  ordinaryDivisorDimension : ℕ
  ordinaryAmbientSmooth : SmoothOfRelativeDimension ordinaryAmbientDimension (Bl[X,I]).hom
  ordinaryDivisorSmooth : SmoothOfRelativeDimension ordinaryDivisorDimension (D[X,I]).hom
  ordinaryAmbientHausdorff : T2Space (ComplexPoint Bl[X,I])
  ordinaryAmbientSecondCountable : SecondCountableTopology (ComplexPoint Bl[X,I])
  ordinaryDivisorHausdorff : T2Space (ComplexPoint D[X,I])
  ordinaryDivisorSecondCountable : SecondCountableTopology (ComplexPoint D[X,I])
  /-- The ordinary class on the exceptional divisor and the associated sign identity. -/
  p : TopCat.singularCohomology (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
    (TopCat.of (ComplexPoint D[X,I])) 2
  p_firstChern :
    letI := ordinaryDivisorSmooth
    letI := ordinaryDivisorHausdorff
    letI := ordinaryDivisorSecondCountable
    let O1 := (InvertibleSheaf.pullback I.exceptionalDivisor.subschemeι).obj
      g.ordinaryCartier.toInvertibleSheaf
    p = complexIntegralClass (TopCat.of (ComplexPoint D[X,I])) 2
      (algebraicLineBundleFirstChernClass D[X,I] ordinaryDivisorDimension O1)
  p_restriction :
    letI := ordinaryAmbientSmooth
    letI := ordinaryAmbientHausdorff
    letI := ordinaryAmbientSecondCountable
    let j : D[X,I] ⟶ Bl[X,I] := Over.homMk I.exceptionalDivisor.subschemeι rfl
    let divClass := complexIntegralClass (TopCat.of (ComplexPoint Bl[X,I])) 2
      (algebraicLineBundleFirstChernClass Bl[X,I] ordinaryAmbientDimension
        g.ordinaryCartier.toInvertibleSheaf.dual)
    p = - (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap j)) 2).hom divClass
  /-- The Borel class on the exceptional divisor for its induced action. -/
  pHat :
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint D̂[X,I]) 2
  pHat_firstChern :
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    let L := (InvertibleSheaf.pullback (E[X,I]).subschemeι).obj
      g.deformationCartier.toInvertibleSheaf
    let core := topologicalLineBundleOnPoints D̂[X,I] L.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)
    pHat = equivariantFirstChernClass (ComplexPoint D̂[X,I]) core.Fiber
      analyticHyperplane.lift analyticHyperplane.lift_one analyticHyperplane.lift_mul
      analyticHyperplane.lift_continuous
  pHat_restriction :
    let act : ModObj (Grp.X T) Wbl[X,I] :=
      letI := g.action
      letI : IsMonHom (Iso.refl (Grp.X T)).hom := show IsMonHom (𝟙 (Grp.X T)) from inferInstance
      ModObj.ofIso (Iso.refl (Grp.X T)) (masterBlowupIso X I)
    letI := act
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Wbl[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Wbl[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul Wbl[X,I]
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    let j : D̂[X,I] ⟶ Wbl[X,I] := Over.homMk (E[X,I]).subschemeι rfl
    let L := g.deformationCartier.toInvertibleSheaf.dual
    let core := topologicalLineBundleOnPoints Wbl[X,I] L.obj
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj)
    let heq : ∀ (t : ℂˣ) (y : ComplexPoint D̂[X,I]), Point.continuousMap j (t • y) =
        t • Point.continuousMap j y := by
      intro t y
      have h := analyticInclusion_equivariant t y
      have hj : j = masterBlowupExceptionalι X I ≫ (masterBlowupIso X I).hom :=
        (masterBlowupExceptionalι_comp_iso X I).symm
      change (t • y) ≫ j =
        lift (ClosedPointAction.pointsEquiv.symm t) (y ≫ j) ≫
          ((𝟙 (T).X ⊗ₘ (masterBlowupIso X I).inv) ≫ g.action.smul ≫ (masterBlowupIso X I).hom)
      rw [hj, ← Category.assoc]
      have h' : (t • y) ≫ masterBlowupExceptionalι X I =
          lift (ClosedPointAction.pointsEquiv.symm t) (y ≫ masterBlowupExceptionalι X I) ≫
            g.action.smul := h
      rw [h', Category.assoc, ← Category.assoc (lift _ (y ≫ masterBlowupExceptionalι X I ≫ _))]
      congr 1
      rw [lift_map, Category.comp_id, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    pHat = - ConcreteCategory.hom (borelRestriction (ModuleCat.of ℂ ℂ) (Point.continuousMap j)
      heq 2)
        (equivariantFirstChernClass (ComplexPoint Wbl[X,I]) core.Fiber
          analyticDivisor.lift analyticDivisor.lift_one analyticDivisor.lift_mul
          analyticDivisor.lift_continuous)

end HodgeAtoms
