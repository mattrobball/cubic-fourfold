module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_comparison

public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Decomposition
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.complex_point_disjoint_open_cover_homeomorph
import TauCeti.AlgebraicTopology.Cohomology.Additivity.Basic
public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization

/-- For a finite enumeration of the connected components of `X` by clopen immersions, restriction
to the components is a bijection on singular cohomology of complex points. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components_internal.hodge_decomposition_components_internal_clopen_native.component_restriction_bijective"]
theorem componentRestriction_bijective
    (X : Over (Spec (CommRingCat.of ℂ))) (n : ℕ) (r : ℕ) (Y : Fin r → Over (Spec (CommRingCat.of ℂ)))
    (i : ∀ a, Y a ⟶ X)
    (hclopen : ∀ a, IsOpenImmersion (i a).left ∧ IsClosedImmersion (i a).left)
    (hcomp : ∀ a, ∃ x : X.left, Set.range (i a).left.base = connectedComponent x)
    (hcover : ∀ x : X.left, ∃ a, Set.range (i a).left.base = connectedComponent x)
    (hdist : ∀ a b : Fin r, a ≠ b → Set.range (i a).left.base ≠ Set.range (i b).left.base) :
    let H := TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n
    Function.Bijective (LinearMap.pi (fun a =>
      (H.map (complexAnalytification.map (i a)).op).hom)) := by
  classical
  dsimp only
  let Rc : ModuleCat.{0} ℂ := ModuleCat.of ℂ (ULift.{0} ℂ)
  let H := TauCeti.singularCohomologyFunctor Rc ℂ Rc n
  let U : Fin r → X.left.Opens :=
    fun a => @Scheme.Hom.opensRange _ _ (i a).left ((hclopen a).1)
  have hUcoe : ∀ a, ↑(U a) = Set.range (i a).left.base :=
    fun a => @Scheme.Hom.coe_opensRange _ _ (i a).left ((hclopen a).1)
  have hUcarrier : ∀ a, (U a).carrier = Set.range (i a).left.base := fun a => hUcoe a
  have hUpair : Pairwise fun a b => Disjoint (U a).carrier (U b).carrier := by
    intro a b hab
    obtain ⟨xa, hxa⟩ := hcomp a
    obtain ⟨xb, hxb⟩ := hcomp b
    have hne : connectedComponent xa ≠ connectedComponent xb := by
      intro h
      exact hdist a b hab (hxa.trans (h.trans hxb.symm))
    rw [show (U a).carrier = connectedComponent xa from by rw [hUcarrier a, hxa],
      show (U b).carrier = connectedComponent xb from by rw [hUcarrier b, hxb]]
    exact connectedComponent_disjoint hne
  have hUcover : (⋃ a, (U a).carrier) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨a, ha⟩ := hcover x
    exact ⟨a, by rw [hUcarrier a, ha]; exact mem_connectedComponent⟩
  have hpiece : ∀ a,
      ∃ e : ComplexPoint (Y a) ≃ₜ ComplexPoint (ComplexPoint.openScheme X (U a)),
        ∀ z, Point.map (ComplexPoint.openInclusion X (U a)) (e z) = Point.map (i a) z := by
    intro a
    have : IsOpenImmersion (i a).left := (hclopen a).1
    let eScheme : (Y a).left ≅ (U a).toScheme :=
      IsOpenImmersion.isoOfRangeEq (i a).left (U a).ι
        (by rw [Scheme.Opens.range_ι, hUcoe a])
    have hfacScheme : eScheme.hom ≫ (U a).ι = (i a).left :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    let eOver : Y a ≅ ComplexPoint.openScheme X (U a) :=
      Over.isoMk eScheme (by
        change eScheme.hom ≫ ((U a).ι ≫ X.hom) = (Y a).hom
        rw [← Category.assoc, hfacScheme]
        exact (i a).w)
    have hfac : eOver.hom ≫ ComplexPoint.openInclusion X (U a) = i a := by
      apply Over.OverMorphism.ext
      change eScheme.hom ≫ (U a).ι = (i a).left
      rw [hfacScheme]
    let eHomeo : ComplexPoint (Y a) ≃ₜ ComplexPoint (ComplexPoint.openScheme X (U a)) :=
      { toFun := fun z => Point.map eOver.hom z
        invFun := fun z => Point.map eOver.inv z
        left_inv := fun z => by
          change Point.map eOver.inv (Point.map eOver.hom z) = z
          rw [← Point.map_comp_apply, eOver.hom_inv_id]
          rfl
        right_inv := fun z => by
          change Point.map eOver.hom (Point.map eOver.inv z) = z
          rw [← Point.map_comp_apply, eOver.inv_hom_id]
          rfl
        continuous_toFun := Point.continuous_map eOver.hom
        continuous_invFun := Point.continuous_map eOver.inv }
    refine ⟨eHomeo, ?_⟩
    intro z
    change Point.map (ComplexPoint.openInclusion X (U a)) (Point.map eOver.hom z) =
      Point.map (i a) z
    rw [← Point.map_comp_apply, hfac]
  have hSigma : ∃ e : (Σ a : Fin r, ComplexPoint (Y a)) ≃ₜ ComplexPoint X,
      ∀ (a : Fin r) (z : ComplexPoint (Y a)), e ⟨a, z⟩ = Point.map (i a) z := by
    choose e he using hpiece
    obtain ⟨eCover, heCover⟩ :=
      HodgeAtoms.complexPoint_disjointOpenCover_homeomorph X U hUpair hUcover
    let mapPieces : (Σ a : Fin r, ComplexPoint (Y a)) →
        (Σ a : Fin r, ComplexPoint (ComplexPoint.openScheme X (U a))) :=
      Sigma.map id fun a z => e a z
    have hPieces : IsHomeomorph mapPieces :=
      IsHomeomorph.sigmaMap (f := id) Function.bijective_id fun a => (e a).isHomeomorph
    refine ⟨(hPieces.homeomorph mapPieces).trans eCover, ?_⟩
    intro a z
    rw [Homeomorph.trans_apply]
    rw [show (hPieces.homeomorph mapPieces) ⟨a, z⟩ = ⟨a, e a z⟩ from rfl]
    exact (heCover a (e a z)).trans (he a z)
  obtain ⟨eHomeo, heHomeo⟩ := hSigma
  let S : Fin r → TopCat := fun a => TopCat.of (ComplexPoint (Y a))
  let eTop : TopCat.of (Σ a, S a) ≅ TopCat.of (ComplexPoint X) := TopCat.isoOfHomeo eHomeo
  have heComp : ∀ a, TopCat.sigmaι S a ≫ eTop.hom = complexAnalytification.map (i a) := by
    intro a
    ext z : 1
    exact heHomeo a z
  let eCoh : H.obj (Opposite.op (TopCat.of (ComplexPoint X))) ≅
      H.obj (Opposite.op (TopCat.of (Σ a, S a))) := H.mapIso eTop.op
  have heCohHom : eCoh.hom = H.map eTop.hom.op := by
    rw [show eCoh.hom = (H.mapIso eTop.op).hom from rfl, Functor.mapIso_hom, Iso.op_hom]
  have hproj : ∀ a, eCoh.hom ≫ H.map (TopCat.sigmaι S a).op =
      H.map (complexAnalytification.map (i a)).op := by
    intro a
    rw [heCohHom, ← H.map_comp, ← op_comp, heComp a]
    rfl
  have hlim : Function.Bijective (LinearMap.pi fun a => (H.map (TopCat.sigmaι S a).op).hom) := by
    have hFan : Limits.IsLimit (Limits.Fan.mk (H.obj (Opposite.op (TopCat.of (Σ a, S a))))
        (fun a => H.map (TopCat.sigmaι S a).op)) :=
      TauCeti.isLimitFanSingularCohomology (X := S) (C := ModuleCat.{0} ℂ) Rc ℂ Rc n
    have hprod : Limits.IsLimit (ModuleCat.productCone fun a => H.obj (Opposite.op (S a))) :=
      ModuleCat.productConeIsLimit _
    let e := Limits.IsLimit.conePointUniqueUpToIso hFan hprod
    have hhom' : e.hom.hom = LinearMap.pi fun a => (H.map (TopCat.sigmaι S a).op).hom := by
      apply LinearMap.ext
      intro x
      funext a
      exact congrArg (fun m => m.hom x)
        (Limits.IsLimit.conePointUniqueUpToIso_hom_comp hFan hprod ⟨a⟩)
    rw [← hhom']
    exact ConcreteCategory.bijective_of_isIso e.hom
  have hT : Function.Bijective (LinearMap.pi fun a =>
      (H.map (complexAnalytification.map (i a)).op).hom) := by
    have hcomp : ⇑(LinearMap.pi fun a =>
        (H.map (complexAnalytification.map (i a)).op).hom) =
        ⇑(LinearMap.pi fun a => (H.map (TopCat.sigmaι S a).op).hom) ∘ ⇑eCoh.hom := by
      funext x a
      exact (congrArg (fun m => m.hom x) (hproj a)).symm
    rw [hcomp]
    exact hlim.comp (ConcreteCategory.bijective_of_isIso eCoh.hom)
  exact hT

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
