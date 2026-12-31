module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.three.line
public import HodgeAtoms.Nodes.«def».qrr_flow.three.relation
public import HodgeAtoms.Nodes.«def».qrr_flow.three.character
public import HodgeAtoms.Nodes.«def».qrr_flow.three.segre.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.ordinary_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product.api
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api

import HodgeAtoms.Nodes.«def».qrr_flow.grr.proj.api
import HodgeAtoms.Nodes.«def».qrr_flow.three.native.api
import HodgeAtoms.Nodes.«def».qrr_flow.three.submap
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped DirectSum
namespace HodgeAtoms
open Stack QRR

/-- On a scheme chart of the stack of lines the tautological subline determines
a map to the topological projectivization, identifying its hyperplane class. -/
theorem qrrFlowGRRChartLine {ar : ℕ} (pos : Fin ar) (F : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf F.scheme)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r) (hV : ∀ x, V.rank x = r)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ (normalChartEtaleModule F.scheme).obj V.obj)
    (atlas : TopologicalVectorBundleOnPointsAtlas F.over r V.obj)
    (_hr' : 1 ≤ r) :
    let T := schemePower F.over ar
    let S : StackOver (Spec (.of ℂ)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
    let p : StackInGroupoids.Hom S.X (schemeStack F.scheme) :=
      schemeStackMap (Limits.WidePullback.π (fun _ : Fin ar => F.over.hom) pos)
    let V' : FiniteLocallyFreeSheaf.FixedRank F.over.left r :=
      ⟨V, (FiniteLocallyFreeSheaf.isConstantRank_iff V r).mpr hV⟩
    let W := (topologicalVectorBundleOnPoints F.over r V' atlas).Fiber
    let P := SymplecticGeometry.Bundle.ProjectiveBundle ℂ (Fin r → ℂ) W
    let πTop : TopCat.of P ⟶ TopCat.of (ComplexPoint F.over) :=
      TopCat.ofHom (SymplecticGeometry.Bundle.ProjectiveBundle.projection ℂ (Fin r → ℂ) W)
    let c1TautInt : (TopCat.of P).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
      TauCeti.lineFirstChernClass ℂ
        (SymplecticGeometry.Bundle.ProjectiveBundle.Tautological ℂ (Fin r → ℂ) W) (Module.finrank_self ℂ)
    let unliftK := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ)
      (ComplexShape.up ℕ) 2).mapIso (singularCochainULiftIso ℂ (TopCat.of P)).1
    let pK : (TopCat.of P).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
      unliftK.hom.hom
        (((singularCoefficientChange.{0} (Int.castRingHom ℂ) (TopCat.of P)).1.2 2).hom
          c1TautInt)
    let ξ : OrdinaryCohomologyRing P ℂ :=
      DirectSum.of (fun n : ℕ => ((TopCat.of P).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2 pK
    ∀ (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack S),
    let E' := stackFiniteLocallyFree_pullback p E
    let hrE := stackFiniteLocallyFree_pullback_rank p E r hr
    let A := stackFiniteLocallyFree_toEtale E'
    let hA := stackFiniteLocallyFree_toEtale_hasRank hS.1 E' r hrE
    let U := stackProjectiveBundleStack S hS.1 A hA
    let π := stackProjectiveBundleProj S hS.1 A hA
    ∀ (Z : Over (Spec (.of ℂ))) (_ : AlgebraicGeometry.IsIntegral Z.left)
      (_ : IsProjective Z.hom) (d : ℕ) (_ : SmoothOfRelativeDimension d Z.hom)
      (_ : T2Space (ComplexPoint Z)) (_ : SecondCountableTopology (ComplexPoint Z))
      (f : Z ⟶ T) (q : StackInGroupoids.Hom (schemeStack Z.left) U.X)
      (_ : q.vcomp π.left = schemeStackMap f.left),
    let B := stackFiniteLocallyFree_pullback q (stackTautologicalLineSubbundle S hS.1 E' hrE).twisting
    ∃ (L : InvertibleSheaf Z.left) (_ : (B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ L.obj)
      (g : C(ComplexPoint Z, P)),
      πTop.hom.comp g = (schemePowerProjTop F.over ar pos).hom.comp (complexAnalytification.map f).hom ∧
      ordinaryCohomologyPullback ℂ g ξ = DirectSum.of (fun n : ℕ =>
        ((TopCat.of (ComplexPoint Z)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 2
        (complexIntegralClass (TopCat.of (ComplexPoint Z)) 2 (algebraicLineBundleFirstChernClass Z d L))  := by
  intro T S p V' W P πTop c1TautInt unliftK pK ξ hS E' hrE A hA U π Z hI hPr d hd hHaus hCount f q hq B
  let t : T ⟶ F.over := Over.homMk (Limits.WidePullback.π (fun _ : Fin ar => F.over.hom) pos)
    (Limits.WidePullback.π_arrow (fun _ : Fin ar => F.over.hom) pos)
  let u := f ≫ t
  let z : (schemeStack Z.left).toSchPseudofunctor.CoGrothendieck := ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩
  let y := (Pseudofunctor.CoGrothendieck.map q).obj z
  obtain ⟨L, eL, i, hi⟩ := qrrFlowPointLine S hS.1 E' hrE y
  obtain ⟨eV⟩ := qrrFlowNativeModel F.scheme V E r hr e
  obtain ⟨eZ⟩ := qrrFlowModelBaseChange u.left E V.obj eV
  have hc : (q.vcomp π.left).vcomp p = schemeStackMap u.left := by
    rw [hq]
    exact (schemeStackMap_comp_eq f.left t.left).symm
  have he : (stackFiniteLocallyFree_pullback π.left E').pullback y =
      (stackFiniteLocallyFree_pullback (schemeStackMap u.left) E).pullback z := by
    rw [← hc]
    exact (stackFiniteLocallyFree_pullback_pullback π.left E' y).trans
      ((stackFiniteLocallyFree_pullback_pullback p E
        ((Pseudofunctor.CoGrothendieck.map π.left).obj y)).trans
        (stackFiniteLocallyFree_pullback_pullback ((q.vcomp π.left).vcomp p) E z).symm)
  let j := eqToIso (congrArg (fun N : FiniteLocallyFreeSheaf Z.left => N.obj) he) ≪≫ eZ
  have hm (x : ComplexPoint Z) : Mono ((Scheme.Modules.pullback x.left).map (i ≫ j.hom)) := by
    have post {D N R : Z.left.Modules} (a : D ⟶ N) (b : N ≅ R)
        (ha : Mono ((Scheme.Modules.pullback x.left).map a)) :
        Mono ((Scheme.Modules.pullback x.left).map (a ≫ b.hom)) := by
      rw [Functor.map_comp]
      infer_instance
    exact post i j (hi x.left)
  obtain ⟨g, hg, hg'⟩ := qrrFlowSublineMap F Z d u r V' atlas L (i ≫ j.hom) hm
  refine ⟨L.dual, ?_, g, hg.trans (qrrFlowGRRProjectedLine pos F.over Z f), hg'⟩
  dsimp only [B]
  rw [stackFiniteLocallyFree_pullback_pullback]
  exact eL
end HodgeAtoms
