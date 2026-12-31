module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.ordinary_exceptional_hyperplane_identity.required_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import Hironaka.Scheme.BlowUp.Defs
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
import Hironaka.Scheme.BlowUpSequence.SmoothCenter
import Hironaka.Scheme.Smooth.ExceptionalDivisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.analytic_chern_helpers
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_closed_immersion_comp
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_dual

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

/-- The first Chern class of the relative hyperplane line on the exceptional divisor is
the negative restriction of the exceptional divisor class, with complex coefficients.
The witnesses supply the identification over the center and the smooth analytic
realizations used to take the two first Chern classes. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.ordinary_exceptional_hyperplane_identity"]
theorem ordinary_exceptional_hyperplane_identity
    {X : Scheme.{0}} (I : X.IdealSheafData)
    (fX : X ⟶ Spec (.of ℂ)) (fZ : I.subscheme ⟶ Spec (.of ℂ))
    (hcompat : I.subschemeι ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth fX] [IsProjective fX] [Smooth fZ]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    let Xtilde := Over.mk (I.blowUpπ ≫ fX)
    let D := Over.mk (I.exceptionalDivisor.subschemeι ≫ Xtilde.hom)
    let j : D ⟶ Xtilde := Over.homMk I.exceptionalDivisor.subschemeι rfl
    let N : I.subscheme.Modules := SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj
    ∃ (hCart : I.exceptionalDivisor.IsEffectiveCartier)
      (hN : Scheme.Modules.isFiniteLocallyFree I.subscheme N)
      (hrank : ∀ x : I.subscheme, ∃ U : I.subscheme.Opens, x ∈ U ∧
        Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj N ≅
          SheafOfModules.free (Fin r))),
      let P := projectiveBundleOfLines I.subscheme N hN r (le_trans (Nat.le_succ 1) hr)
        (fun x => by
          obtain ⟨U, hxU, hIso⟩ := hrank x
          exact ⟨U, hxU, hIso.map fun e => e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)
      ∃ (e : D.left ≅ P.1.left) (dX dD : ℕ)
        (hX : SmoothOfRelativeDimension dX Xtilde.hom)
        (hD : SmoothOfRelativeDimension dD D.hom)
        (hX₂ : T2Space (ComplexPoint Xtilde))
        (hD₂ : T2Space (ComplexPoint D))
        (hXcount : SecondCountableTopology (ComplexPoint Xtilde))
        (hDcount : SecondCountableTopology (ComplexPoint D)),
        e.hom ≫ P.1.hom =
            (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι ∧
          letI := hX
          letI := hD
          letI := hX₂
          letI := hD₂
          letI := hXcount
          letI := hDcount
          let O1 := (InvertibleSheaf.pullback e.hom).obj P.2
          let p := complexIntegralClass (TopCat.of (ComplexPoint D)) 2
            (algebraicLineBundleFirstChernClass D dD O1)
          let divClass := complexIntegralClass (TopCat.of (ComplexPoint Xtilde)) 2
            (algebraicLineBundleFirstChernClass Xtilde dX hCart.toInvertibleSheaf.dual)
          p = -(TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap j)) 2).hom divClass := by
  obtain ⟨hCartR, hjR, hExc, hIqc, hC, eK, hK, eC, heπ, hemap, hCflf, eBidual, hbid, hN,
    hrankR, hDD, φ, hφ, hφπ, -, qI, hqI, α, -, β, -⟩ :=
    ordinary_exceptional_hyperplane_required_data I fX fZ hcompat r hr hcodim
  have hCartT : I.exceptionalDivisor.IsEffectiveCartier := by
    rw [hExc]
    exact hCartR
  haveI hSmoothι : Smooth (I.subschemeι ≫ fX) := by
    rw [hcompat]
    infer_instance
  obtain ⟨nX, hnX⟩ := Smooth.exists_smoothOfRelativeDimension fX
  obtain ⟨nZ, hnZ⟩ := Smooth.exists_smoothOfRelativeDimension fZ
  letI : SmoothOfRelativeDimension nX fX := hnX
  letI : SmoothOfRelativeDimension nZ fZ := hnZ
  haveI hSmoothZ : SmoothOfRelativeDimension nZ (I.subschemeι ≫ fX) := by
    rw [hcompat]
    exact hnZ
  have hXdim : SmoothOfRelativeDimension nX (I.blowUpπ ≫ fX) :=
    smoothOfRelativeDimension_blowUpπ_comp_of_smooth fX nX I
  have hdimNat : nX = nZ + r := by
    have hdimX : topologicalKrullDim X = nX :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension fX
    have hdimZ : topologicalKrullDim I.subscheme = nZ :=
      TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
        (I.subschemeι ≫ fX)
    letI : X.Over (Spec (.of ℂ)) := ⟨fX⟩
    letI : I.subscheme.Over (Spec (.of ℂ)) := ⟨fZ⟩
    haveI : I.subschemeι.IsOver (Spec (.of ℂ)) := ⟨hcompat⟩
    haveI hLFTX : LocallyOfFiniteType (X ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType fX)
    haveI hLFTZ : LocallyOfFiniteType (I.subscheme ↘ Spec (.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType fZ)
    let generic : I.subscheme := genericPoint I.subscheme
    have hη0 : Order.coheight generic = 0 :=
      Order.IsMax.coheight_eq_zero TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint
    obtain ⟨k, hk, hkX⟩ := hcodim generic
    have hk0 : k = 0 := by
      apply WithTop.coe_injective
      calc
        (k : ℕ∞) = Order.coheight generic := hk
        _ = 0 := hη0
    have hηX : Order.coheight (I.subschemeι generic) = r := by
      simpa [hk0] using hkX.symm
    have hheight (z : I.subscheme) : Order.height (I.subschemeι z) = Order.height z :=
      TauCeti.AlgebraicGeometry.height_apply_eq_height_of_residueDegree_ne_zero ℂ
        I.subschemeι (by
          rw [AlgebraicGeometry.Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks]
          exact one_ne_zero)
    have hsumZ :
        (Order.coheight generic : WithBot ℕ∞) + (Order.height generic : WithBot ℕ∞) =
          (nZ : WithBot ℕ∞) := by
      rw [← hdimZ]
      exact TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ generic
    have hsumX :
        (Order.coheight (I.subschemeι generic) : WithBot ℕ∞) +
          (Order.height (I.subschemeι generic) : WithBot ℕ∞) = (nX : WithBot ℕ∞) := by
      rw [← hdimX]
      exact TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim ℂ
        (I.subschemeι generic)
    have hheightGeneric : (Order.height generic : WithBot ℕ∞) = (nZ : WithBot ℕ∞) := by
      simpa [hη0] using hsumZ
    have hdimWB : (r : WithBot ℕ∞) + (nZ : WithBot ℕ∞) = (nX : WithBot ℕ∞) := by
      calc
        (r : WithBot ℕ∞) + (nZ : WithBot ℕ∞) =
            (Order.coheight (I.subschemeι generic) : WithBot ℕ∞) +
              (Order.height (I.subschemeι generic) : WithBot ℕ∞) := by
                rw [hηX, hheight generic, ← hheightGeneric]
                norm_cast
        _ = (nX : WithBot ℕ∞) := hsumX
    have hcast : r + nZ = nX := by exact_mod_cast hdimWB
    omega
  have hrle : r ≤ nX := by omega
  haveI hSmoothZ' : SmoothOfRelativeDimension (nX - r) (I.subschemeι ≫ fX) := by
    rw [hcompat, show nX - r = nZ by omega]
    exact hnZ
  have hDdim : SmoothOfRelativeDimension (nX - 1)
      (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX) := by
    rw [hExc]
    exact smoothOfRelativeDimension_exceptional fX nX r I hrle
  haveI hprojOverX : IsProjective (Over.mk fX).hom :=
    inferInstanceAs (IsProjective fX)
  haveI hprojXtilde : IsProjective (I.blowUpπ ≫ fX) :=
    (blowup_projectivity (X := Over.mk fX) I).2
  haveI hprojD : IsProjective
      (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX) :=
    projective_closedImmersion_comp _ _ inferInstance hprojXtilde
  haveI hLFTXtilde : LocallyOfFiniteType (I.blowUpπ ≫ fX) := inferInstance
  haveI hQCXtilde : QuasiCompact (I.blowUpπ ≫ fX) := inferInstance
  haveI hLFTD : LocallyOfFiniteType (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX) :=
    inferInstance
  haveI hQCD : QuasiCompact (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX) :=
    inferInstance
  haveI hprojXtilde' : IsProjective
      (Over.mk (I.blowUpπ ≫ fX)).hom := hprojXtilde
  haveI hprojD' : IsProjective
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)).hom := hprojD
  haveI hLFTXtilde' : LocallyOfFiniteType (Over.mk (I.blowUpπ ≫ fX)).hom := hLFTXtilde
  haveI hQCXtilde' : QuasiCompact (Over.mk (I.blowUpπ ≫ fX)).hom := hQCXtilde
  haveI hLFTD' : LocallyOfFiniteType
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)).hom := hLFTD
  haveI hQCD' : QuasiCompact
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)).hom := hQCD
  refine ⟨hCartT, hN, hrankR, eC ≪≫ φ, nX, nX - 1, hXdim, hDdim, inferInstance,
    inferInstanceAs (T2Space (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)))), ?_, ?_, hφπ, ?_⟩
  · exact generalAnalyticLineBundle_finite_type_second_countable _
  · exact generalAnalyticLineBundle_finite_type_second_countable
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))
  · haveI : SmoothOfRelativeDimension (nX - 1)
        (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)).hom := hDdim
    haveI : SmoothOfRelativeDimension nX (Over.mk (I.blowUpπ ≫ fX)).hom := hXdim
    haveI : SecondCountableTopology (ComplexPoint (Over.mk (I.blowUpπ ≫ fX))) :=
      generalAnalyticLineBundle_finite_type_second_countable _
    haveI : SecondCountableTopology (ComplexPoint
        (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))) :=
      generalAnalyticLineBundle_finite_type_second_countable _
    dsimp only
    show complexIntegralClass
          (TopCat.of (ComplexPoint
            (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)))) 2
          (algebraicLineBundleFirstChernClass _ (nX - 1)
            ((InvertibleSheaf.pullback (eC ≪≫ φ).hom).obj
              (projectiveBundleOfLines I.subscheme _ hN r (by omega)
                (fun x => by
                  obtain ⟨U, hxU, hIso⟩ := hrankR x
                  exact ⟨U, hxU, hIso.map fun e =>
                    e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).2)) =
        -(TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (Point.continuousMap
              (Over.homMk I.exceptionalDivisor.subschemeι rfl :
                Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX) ⟶
                  Over.mk (I.blowUpπ ≫ fX)))) 2).hom
          (complexIntegralClass (TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ fX)))) 2
            (algebraicLineBundleFirstChernClass _ nX hCartT.toInvertibleSheaf.dual))
    have hP2 : (projectiveBundleOfLines I.subscheme _ hN r (by omega)
          (fun x => by
            obtain ⟨U, hxU, hIso⟩ := hrankR x
            exact ⟨U, hxU, hIso.map fun e =>
              e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).2 =
        InvertibleSheaf.dual (HodgeAtoms.Stack.schemeTautologicalLine
          (HodgeAtoms.Stack.dualQuasicoherent
            ⟨SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj, hN⟩)) := rfl
    have hA1 : algebraicLineBundleFirstChernClass
          (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)) (nX - 1)
          ((InvertibleSheaf.pullback (eC ≪≫ φ).hom).obj
            (projectiveBundleOfLines I.subscheme _ hN r (by omega)
              (fun x => by
                obtain ⟨U, hxU, hIso⟩ := hrankR x
                exact ⟨U, hxU, hIso.map fun e =>
                  e ≪≫ SheafOfModules.freeCongr Equiv.ulift.symm⟩)).2) =
        -algebraicLineBundleFirstChernClass
          (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)) (nX - 1)
          ((InvertibleSheaf.pullback (eC ≪≫ φ).hom).obj
            (HodgeAtoms.Stack.schemeTautologicalLine
              (HodgeAtoms.Stack.dualQuasicoherent
                ⟨SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj,
                  hN⟩))) := by
      rw [hP2]
      rw [algebraicLineBundleFirstChernClass_of_iso _ _
        ⟨(ObjectProperty.ι _).mapIso (InvertibleSheaf.pullbackDualIso (eC ≪≫ φ).hom _)⟩]
      exact algebraicLineBundleFirstChernClass_dual _ _ _
    have hA2 : algebraicLineBundleFirstChernClass
          (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)) (nX - 1)
          ((InvertibleSheaf.pullback (eC ≪≫ φ).hom).obj
            (HodgeAtoms.Stack.schemeTautologicalLine
              (HodgeAtoms.Stack.dualQuasicoherent
                ⟨SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj,
                  hN⟩))) =
        algebraicLineBundleFirstChernClass
          (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)) (nX - 1)
          ((InvertibleSheaf.pullback
              ((I.comapIso I.blowUpπ).hom ≫ pullback.fst I.blowUpπ I.subschemeι)).obj
            (InvertibleSheaf.dual hCartR.toInvertibleSheaf)) :=
      algebraicLineBundleFirstChernClass_of_iso _ _
        ⟨(ObjectProperty.ι _).mapIso β.symm⟩
    have hisoSheaf : (InvertibleSheaf.dual hCartR.toInvertibleSheaf).obj ≅
        (InvertibleSheaf.dual hCartT.toInvertibleSheaf).obj :=
      eqToIso (by
        rw [InvertibleSheaf.dual_obj, InvertibleSheaf.dual_obj,
          hCartR.toInvertibleSheaf_obj, hCartT.toInvertibleSheaf_obj,
          congrArg (fun J => J.sheaf) hExc])
    have hjOver : (Over.homMk I.exceptionalDivisor.subschemeι rfl :
          Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX) ⟶
            Over.mk (I.blowUpπ ≫ fX)).left = I.exceptionalDivisor.subschemeι := rfl
    have hA3 : algebraicLineBundleFirstChernClass
          (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)) (nX - 1)
          ((InvertibleSheaf.pullback
              ((I.comapIso I.blowUpπ).hom ≫ pullback.fst I.blowUpπ I.subschemeι)).obj
            (InvertibleSheaf.dual hCartR.toInvertibleSheaf)) =
        algebraicLineBundleFirstChernClass
          (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)) (nX - 1)
          ((InvertibleSheaf.pullback
              (Over.homMk I.exceptionalDivisor.subschemeι rfl :
                Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX) ⟶
                  Over.mk (I.blowUpπ ≫ fX)).left).obj
            (InvertibleSheaf.dual hCartT.toInvertibleSheaf)) :=
      algebraicLineBundleFirstChernClass_of_iso _ _
        ⟨eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
          (Scheme.Modules.pullback
            ((I.comapIso I.blowUpπ).hom ≫ pullback.fst I.blowUpπ I.subschemeι)).mapIso
            hisoSheaf ≪≫
          eqToIso (congrArg
            (fun f => (Scheme.Modules.pullback f).obj
              (InvertibleSheaf.dual hCartT.toInvertibleSheaf).obj)
            (hjR.trans hjOver.symm)) ≪≫
          eqToIso (InvertibleSheaf.pullback_obj_obj _ _).symm⟩
    have hA4 : algebraicLineBundleFirstChernClass
          (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)) (nX - 1)
          ((InvertibleSheaf.pullback
              (Over.homMk I.exceptionalDivisor.subschemeι rfl :
                Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX) ⟶
                  Over.mk (I.blowUpπ ≫ fX)).left).obj
            (InvertibleSheaf.dual hCartT.toInvertibleSheaf)) =
        AlgebraicTopology.Singular.cohomologyMap ℤ 2
          (TopCat.ofHom (Point.continuousMap
            (Over.homMk I.exceptionalDivisor.subschemeι rfl :
              Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX) ⟶
                Over.mk (I.blowUpπ ≫ fX))))
          (algebraicLineBundleFirstChernClass (Over.mk (I.blowUpπ ≫ fX)) nX
            (InvertibleSheaf.dual hCartT.toInvertibleSheaf)) :=
      (algebraicLineBundleFirstChernClass_pullback _ _ _ _
        (Over.homMk I.exceptionalDivisor.subschemeι rfl :
          Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX) ⟶
            Over.mk (I.blowUpπ ≫ fX)) _).symm
    rw [hA1, hA2, hA3, hA4, complexIntegralClass_neg,
      complexIntegralClass_singularCohomologyMap]

end HodgeAtoms
