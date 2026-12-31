module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Associativity
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import TauCeti.AlgebraicGeometry.Geometrically.Irreducible
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.Topology.Sheaves.Abelian
import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension


public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory AlgebraicTopology
open TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

namespace ChernPairing

lemma p5_and_w55_props :
    let P5O : Over (Spec (CommRingCat.of ℂ)) := (standardProjectiveO1 5).1
    let W55 : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (pullback.fst P5O.hom P5O.hom ≫ P5O.hom)
    SmoothOfRelativeDimension 5 P5O.hom ∧
      Smooth P5O.hom ∧
      IsProjective P5O.hom ∧
      AlgebraicGeometry.IsIntegral P5O.left ∧
      SmoothOfRelativeDimension 10 W55.hom ∧
      Smooth W55.hom ∧
      IsProjective W55.hom ∧
      AlgebraicGeometry.IsIntegral W55.left ∧
      IsLocallyNoetherian W55.left ∧
      LocallyOfFiniteType W55.hom ∧
      IsSeparated W55.hom ∧
      QuasiCompact W55.hom := by
  intro P5O W55
  have hSmBase : SmoothOfRelativeDimension 5 (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) :=
    projective_space_smooth_relative_dimension 5
  have hcmp : (standardProjectiveComparison 5).hom ≫
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) = P5O.hom := by
    have h1 : (standardProjectiveComparison 5).hom ≫
        ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)) =
        Proj.projToSpec (Fin 6) ℂ := IsPullback.isoPullback_hom_fst _
    have hProj : P5O.hom = Proj.projToSpec (Fin 6) ℂ := by
      change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
      rw [Proj.toSpecCoeff_def]
      rfl
    exact h1.trans hProj.symm
  have hSm5 : SmoothOfRelativeDimension 5 P5O.hom := by
    rw [← hcmp]
    simpa only [Nat.zero_add] using
      smoothOfRelativeDimension_comp (n := 0) (m := 5) (standardProjectiveComparison 5).hom
        (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
  have hSmP5 : Smooth P5O.hom := SmoothOfRelativeDimension.smooth 5 P5O.hom
  have hProjP5 : IsProjective P5O.hom :=
    ⟨⟨{ ambientDimension := 5
        immersion := (standardProjectiveComparison 5).hom
        immersion_toBase := hcmp }⟩⟩
  have hRedP5 : AlgebraicGeometry.IsReduced P5O.left := _root_.isReduced_of_smooth P5O.hom
  have hIrrP5 : IrreducibleSpace P5O.left := by
    haveI := (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.projective_space_variety.integral_connected ℂ 5).1
    exact (inferInstance : IrreducibleSpace (Proj (MvPolynomial.homogeneousSubmodule (Fin (5 + 1)) ℂ)))
  have hIntP5 : AlgebraicGeometry.IsIntegral P5O.left :=
    isIntegral_of_irreducibleSpace_of_isReduced P5O.left
  let P5V : SmoothProjectiveComplexVariety :=
    { scheme := P5O.left
      isIntegral := hIntP5
      structureMap := P5O.hom
      smooth := hSmP5
      projective := hProjP5 }
  have hPow :
      AlgebraicGeometry.IsIntegral (schemePower P5O 2).left ∧
        IsLocallyNoetherian (schemePower P5O 2).left ∧
        IsProjective (schemePower P5O 2).hom ∧
        LocallyOfFiniteType (schemePower P5O 2).hom ∧
        IsSeparated (schemePower P5O 2).hom ∧
        QuasiCompact (schemePower P5O 2).hom :=
    schemePower_projective_integral P5V 2
  -- Canonical iso `e : schemePower P5O 2 ≅ W55` over `Spec ℂ`.
  let fHom : widePullback (Spec (CommRingCat.of ℂ)) (fun _ : Fin 2 => P5O.left) (fun _ : Fin 2 => P5O.hom) ⟶
      pullback P5O.hom P5O.hom :=
    pullback.lift
      (WidePullback.π (fun _ : Fin 2 => P5O.hom) 0)
      (WidePullback.π (fun _ : Fin 2 => P5O.hom) 1)
      ((WidePullback.π_arrow (fun _ : Fin 2 => P5O.hom) 0).trans
        (WidePullback.π_arrow (fun _ : Fin 2 => P5O.hom) 1).symm)
  let fInv : pullback P5O.hom P5O.hom ⟶
      widePullback (Spec (CommRingCat.of ℂ)) (fun _ : Fin 2 => P5O.left) (fun _ : Fin 2 => P5O.hom) :=
    WidePullback.lift (pullback.fst P5O.hom P5O.hom ≫ P5O.hom)
      (fun i => if i = 0 then pullback.fst P5O.hom P5O.hom else pullback.snd P5O.hom P5O.hom)
      (fun i => by
        fin_cases i
        · simp
        · simp [pullback.condition])
  let e : schemePower P5O 2 ≅ W55 :=
    { hom := Over.homMk fHom (by
        change fHom ≫ pullback.fst P5O.hom P5O.hom ≫ P5O.hom =
          WidePullback.base (fun _ : Fin 2 => P5O.hom)
        dsimp only [fHom]
        rw [pullback.lift_fst_assoc, WidePullback.π_arrow])
      inv := Over.homMk fInv (by
        change fInv ≫ WidePullback.base (fun _ : Fin 2 => P5O.hom) =
          pullback.fst P5O.hom P5O.hom ≫ P5O.hom
        dsimp only [fInv]
        exact WidePullback.lift_base _ _ _ _)
      hom_inv_id := by
        apply Over.OverMorphism.ext
        change fHom ≫ fInv = 𝟙 _
        apply WidePullback.hom_ext
        · intro i
          rw [Category.assoc, Category.id_comp]
          dsimp only [fInv]
          rw [WidePullback.lift_π]
          fin_cases i
          · dsimp only [fHom]; simp
          · dsimp only [fHom]; simp
        · rw [Category.assoc, Category.id_comp]
          dsimp only [fInv, fHom]
          rw [WidePullback.lift_base, pullback.lift_fst_assoc, WidePullback.π_arrow]
      inv_hom_id := by
        apply Over.OverMorphism.ext
        change fInv ≫ fHom = 𝟙 _
        apply pullback.hom_ext
        · rw [Category.assoc, Category.id_comp]
          dsimp only [fHom, fInv]
          rw [pullback.lift_fst, WidePullback.lift_π]
          simp
        · rw [Category.assoc, Category.id_comp]
          dsimp only [fHom, fInv]
          rw [pullback.lift_snd, WidePullback.lift_π]
          simp }
  have : IsIso e.hom.left :=
    ⟨e.inv.left, congrArg CommaMorphism.left e.hom_inv_id, congrArg CommaMorphism.left e.inv_hom_id⟩
  have : IsIso e.inv.left :=
    ⟨e.hom.left, congrArg CommaMorphism.left e.inv_hom_id, congrArg CommaMorphism.left e.hom_inv_id⟩
  have hSmFst : SmoothOfRelativeDimension 5 (pullback.fst P5O.hom P5O.hom) := inferInstance
  have hSm10 : SmoothOfRelativeDimension 10 W55.hom := by
    change SmoothOfRelativeDimension 10 (pullback.fst P5O.hom P5O.hom ≫ P5O.hom)
    exact smoothOfRelativeDimension_comp (n := 5) (m := 5) (pullback.fst P5O.hom P5O.hom) P5O.hom
  have hSmW : Smooth W55.hom := SmoothOfRelativeDimension.smooth 10 W55.hom
  have hProjW : IsProjective W55.hom := by
    obtain ⟨P⟩ := hPow.2.2.1.nonempty_presentation
    have := P.isClosedImmersion
    exact ⟨⟨{ ambientDimension := P.ambientDimension
              immersion := e.inv.left ≫ P.immersion
              immersion_toBase := by rw [Category.assoc, P.immersion_toBase]; exact Over.w e.inv }⟩⟩
  have hIntW : AlgebraicGeometry.IsIntegral W55.left := by
    have : AlgebraicGeometry.IsIntegral (schemePower P5O 2).left := hPow.1
    have : AlgebraicGeometry.IsReduced W55.left := isReduced_of_isOpenImmersion e.inv.left
    have : IrreducibleSpace W55.left :=
      (e.hom.left.homeomorph).irreducibleSpace_iff.mp inferInstance
    exact isIntegral_of_irreducibleSpace_of_isReduced W55.left
  have hLftW : LocallyOfFiniteType W55.hom := by
    rw [← Over.w e.inv]; have := hPow.2.2.2.1; infer_instance
  have hNoethW : IsLocallyNoetherian W55.left :=
    LocallyOfFiniteType.isLocallyNoetherian W55.hom
  have hSepW : IsSeparated W55.hom := by
    rw [← Over.w e.inv]; have := hPow.2.2.2.2.1; infer_instance
  have hQcW : QuasiCompact W55.hom := by
    rw [← Over.w e.inv]; have := hPow.2.2.2.2.2; infer_instance
  exact ⟨hSm5, hSmP5, hProjP5, hIntP5, hSm10, hSmW, hProjW, hIntW, hNoethW, hLftW, hSepW, hQcW⟩

lemma shortComplex_homologyπ_mapHomologyIso_hom
    {C D : Type*} [Category C] [Category D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    [S.HasHomology] [(S.map F).HasHomology] [F.PreservesLeftHomologyOf S] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  rw [S.homologyData.left.mapHomologyIso_eq F, S.homologyData.left.mapCyclesIso_eq F]
  simp only [Iso.trans_hom, Functor.mapIso_symm, Category.assoc]
  rw [← cancel_epi (S.homologyData.left.map F).cyclesIso.inv]
  have h1 : (S.homologyData.left.map F).cyclesIso.inv ≫ (S.map F).homologyπ =
      (S.homologyData.left.map F).π ≫ (S.homologyData.left.map F).homologyIso.inv := by
    simp only [ShortComplex.homologyπ, ShortComplex.LeftHomologyData.homologyIso,
      ShortComplex.LeftHomologyData.cyclesIso, ShortComplex.LeftHomologyData.leftHomologyIso]
    exact (ShortComplex.leftHomologyπ_naturality'_assoc _ _ _ _).symm
  rw [reassoc_of% h1, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  change F.map S.homologyData.left.π ≫ F.map S.homologyData.left.homologyIso.inv =
    F.map S.homologyData.left.cyclesIso.inv ≫ F.map S.homologyπ
  rw [← F.map_comp, ← F.map_comp]
  congr 1
  simp only [ShortComplex.homologyπ, ShortComplex.LeftHomologyData.homologyIso,
    ShortComplex.LeftHomologyData.cyclesIso, ShortComplex.LeftHomologyData.leftHomologyIso]
  exact ShortComplex.leftHomologyπ_naturality'_assoc _ _ _ _

end ChernPairing

end HodgeAtoms
end
