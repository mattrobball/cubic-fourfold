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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.cochain_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.de_rham_hodge_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component.api.mem_hodgeComponentULift_iff
public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization

/-- Two integral smooth projective clopen immersions into `X` with the same image pull back the
singular type-`(p,q)` pieces of their sources to the same subspace of the cohomology of `X`. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components_internal.hodge_decomposition_components_internal_clopen_native.piece_comap_eq"]
theorem clopenImmersion_pieceComap_eq
    (X : Over (Spec (CommRingCat.of ℂ))) (n : ℕ) (pq : ↥(Finset.antidiagonal n))
    (Y : Over (Spec (CommRingCat.of ℂ))) (i : Y ⟶ X)
    (_ : IsOpenImmersion i.left) (_ : IsClosedImmersion i.left)
    (hI : AlgebraicGeometry.IsIntegral Y.left) (hS : Smooth Y.hom) (hP : IsProjective Y.hom)
    (Y' : Over (Spec (CommRingCat.of ℂ))) (i' : Y' ⟶ X)
    (_ : IsOpenImmersion i'.left) (_ : IsClosedImmersion i'.left)
    (hI' : AlgebraicGeometry.IsIntegral Y'.left) (hS' : Smooth Y'.hom) (hP' : IsProjective Y'.hom)
    (hrange : Set.range i.left.base = Set.range i'.left.base) :
    let H := TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n
    (
        letI := hI
        letI := hS
        letI := hP
        let E := Fin (TopologicalSpace.dim Y.left) → ℂ
        letI : IsManifold 𝓘(ℝ, E) ∞ (ComplexPoint Y) :=
          IsManifold.restrictScalars ℝ
            (inferInstance : IsManifold 𝓘(ℂ, E) ∞ (ComplexPoint Y))
        let T := complexAnalytification.obj Y
        let e := (HomologicalComplex.homologyFunctor _ _ n).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ T).1.symm
        let piece : Submodule ℂ
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n).obj
              (Opposite.op (TopCat.of (ComplexPoint Y))) : Type) :=
          (Finset.mem_antidiagonal.mp pq.property) ▸
            (HodgeAtoms.deRhamClass (E := E) (ComplexPoint Y)).2 pq.val.1 pq.val.2
        (piece.map e.hom.hom).comap (H.map (complexAnalytification.map i).op).hom) =
    (
        letI := hI'
        letI := hS'
        letI := hP'
        let E := Fin (TopologicalSpace.dim Y'.left) → ℂ
        letI : IsManifold 𝓘(ℝ, E) ∞ (ComplexPoint Y') :=
          IsManifold.restrictScalars ℝ
            (inferInstance : IsManifold 𝓘(ℂ, E) ∞ (ComplexPoint Y'))
        let T := complexAnalytification.obj Y'
        let e := (HomologicalComplex.homologyFunctor _ _ n).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ T).1.symm
        let piece : Submodule ℂ
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n).obj
              (Opposite.op (TopCat.of (ComplexPoint Y'))) : Type) :=
          (Finset.mem_antidiagonal.mp pq.property) ▸
            (HodgeAtoms.deRhamClass (E := E) (ComplexPoint Y')).2 pq.val.1 pq.val.2
        (piece.map e.hom.hom).comap (H.map (complexAnalytification.map i').op).hom) := by
  classical
  rename_i hopen hclosed hopen' hclosed'
  obtain ⟨⟨p, q⟩, hpq⟩ := pq
  have hdeg : p + q = n := Finset.mem_antidiagonal.mp hpq
  subst hdeg
  intro H
  haveI : IsOpenImmersion i.left := hopen
  haveI : IsOpenImmersion i'.left := hopen'
  haveI : AlgebraicGeometry.IsIntegral Y.left := hI
  haveI : Smooth Y.hom := hS
  haveI : IsProjective Y.hom := hP
  haveI : AlgebraicGeometry.IsIntegral Y'.left := hI'
  haveI : Smooth Y'.hom := hS'
  haveI : IsProjective Y'.hom := hP'
  -- the two clopen immersions are isomorphic over `X`
  let eScheme : Y.left ≅ Y'.left := IsOpenImmersion.isoOfRangeEq i.left i'.left hrange
  have hfacScheme : eScheme.hom ≫ i'.left = i.left :=
    IsOpenImmersion.isoOfRangeEq_hom_fac i.left i'.left hrange
  have hfacScheme' : eScheme.inv ≫ i.left = i'.left :=
    IsOpenImmersion.isoOfRangeEq_inv_fac i.left i'.left hrange
  have he : eScheme.hom ≫ Y'.hom = Y.hom := by
    rw [← Over.w i', ← Over.w i, ← Category.assoc, hfacScheme]
  have he' : eScheme.inv ≫ Y.hom = Y'.hom := by
    rw [← Over.w i, ← Over.w i', ← Category.assoc, hfacScheme']
  -- rewrite the goal in the shape of the lifted Hodge component
  let Rc : ModuleCat.{0} ℂ := ModuleCat.of ℂ (ULift.{0} ℂ)
  let EY : Type := Fin (TopologicalSpace.dim Y.left) → ℂ
  let EY' : Type := Fin (TopologicalSpace.dim Y'.left) → ℂ
  letI : IsManifold 𝓘(ℝ, EY) ∞ (ComplexPoint Y) :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, EY) ∞ (ComplexPoint Y))
  letI : IsManifold 𝓘(ℝ, EY') ∞ (ComplexPoint Y') :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, EY') ∞ (ComplexPoint Y'))
  letI : CompactSpace (ComplexPoint Y) :=
    AlgebraicGeometry.IsProjective.complexPoint_compactSpace (X := Y)
  letI : CompactSpace (ComplexPoint Y') :=
    AlgebraicGeometry.IsProjective.complexPoint_compactSpace (X := Y')
  change (hodgeComponentULift (E := EY) (ComplexPoint Y) p q).comap
      (TopCat.singularCohomologyMap (R := Rc) (k := ℂ) (M := Rc)
        (TopCat.ofHom (Point.continuousMap i)) (p + q)).hom =
    (hodgeComponentULift (E := EY') (ComplexPoint Y') p q).comap
      (TopCat.singularCohomologyMap (R := Rc) (k := ℂ) (M := Rc)
        (TopCat.ofHom (Point.continuousMap i')) (p + q)).hom
  -- naturality of the coefficient comparison
  let V : SmoothProjectiveComplexVariety :=
    { scheme := Y.left, isIntegral := hI, structureMap := Y.hom, smooth := hS, projective := hP }
  have hnat := singularCochainULift_and_coeffChange_naturality V V (Iso.refl V.scheme) (by simp)
  have hULnatHom : ∀ {A B : TopCat.{0}} (f : A ⟶ B)
      (x : (TopCat.singularCohomology Rc ℂ Rc B (p + q))),
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (p + q)).mapIso
        (HodgeAtoms.singularCochainULiftIso ℂ A).1).hom.hom)
        ((TopCat.singularCohomologyMap (R := Rc) (k := ℂ) (M := Rc) f (p + q)).hom x) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) f (p + q)).hom
        (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) (p + q)).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ B).1).hom.hom x) := by
    intro A B f x
    exact congrArg (fun m => m.hom x) (hnat.1 ℂ f (p + q))
  -- pullback along the isomorphism preserves the lifted components, both ways
  have hpres : ∀ x ∈ hodgeComponentULift (E := EY') (ComplexPoint Y') p q,
      (TopCat.singularCohomologyMap (R := Rc) (k := ℂ) (M := Rc)
        (TopCat.ofHom (Point.continuousMap (Over.homMk eScheme.hom he : Y ⟶ Y'))) (p + q)).hom x ∈
        hodgeComponentULift (E := EY) (ComplexPoint Y) p q := by
    intro x hx
    rw [mem_hodgeComponentULift_iff] at hx
    rw [mem_hodgeComponentULift_iff]
    rw [hULnatHom (A := TopCat.of (ComplexPoint Y)) (B := TopCat.of (ComplexPoint Y'))
      (TopCat.ofHom (Point.continuousMap (Over.homMk eScheme.hom he : Y ⟶ Y'))) x]
    exact holomorphic_pullback_mem_deRhamHodge Y Y' (TopologicalSpace.dim Y.left)
      (TopologicalSpace.dim Y'.left) (Over.homMk eScheme.hom he : Y ⟶ Y') p q _ hx
  have hpres' : ∀ x ∈ hodgeComponentULift (E := EY) (ComplexPoint Y) p q,
      (TopCat.singularCohomologyMap (R := Rc) (k := ℂ) (M := Rc)
        (TopCat.ofHom (Point.continuousMap (Over.homMk eScheme.inv he' : Y' ⟶ Y))) (p + q)).hom x ∈
        hodgeComponentULift (E := EY') (ComplexPoint Y') p q := by
    intro x hx
    rw [mem_hodgeComponentULift_iff] at hx
    rw [mem_hodgeComponentULift_iff]
    rw [hULnatHom (A := TopCat.of (ComplexPoint Y')) (B := TopCat.of (ComplexPoint Y))
      (TopCat.ofHom (Point.continuousMap (Over.homMk eScheme.inv he' : Y' ⟶ Y))) x]
    exact holomorphic_pullback_mem_deRhamHodge Y' Y (TopologicalSpace.dim Y'.left)
      (TopologicalSpace.dim Y.left) (Over.homMk eScheme.inv he' : Y' ⟶ Y) p q _ hx
  -- the key comparison
  have hkey : (hodgeComponentULift (E := EY) (ComplexPoint Y) p q).comap
      (TopCat.singularCohomologyMap (R := Rc) (k := ℂ) (M := Rc)
        (TopCat.ofHom (Point.continuousMap (Over.homMk eScheme.hom he : Y ⟶ Y'))) (p + q)).hom
      = hodgeComponentULift (E := EY') (ComplexPoint Y') p q := by
    apply le_antisymm
    · intro x hx
      rw [Submodule.mem_comap] at hx
      have htopid : TopCat.ofHom (Point.continuousMap (Over.homMk eScheme.inv he' : Y' ⟶ Y)) ≫
          TopCat.ofHom (Point.continuousMap (Over.homMk eScheme.hom he : Y ⟶ Y')) = 𝟙 _ := by
        apply TopCat.hom_ext
        apply ContinuousMap.ext
        intro z
        apply Over.OverMorphism.ext
        show (z.left ≫ (Over.homMk eScheme.inv he' : Y' ⟶ Y).left) ≫
          (Over.homMk eScheme.hom he : Y ⟶ Y').left = z.left
        change (z.left ≫ eScheme.inv) ≫ eScheme.hom = z.left
        rw [Category.assoc, eScheme.inv_hom_id, Category.comp_id]
      have hcomp : TopCat.singularCohomologyMap (R := Rc) (k := ℂ) (M := Rc)
          (TopCat.ofHom (Point.continuousMap (Over.homMk eScheme.hom he : Y ⟶ Y'))) (p + q) ≫
          TopCat.singularCohomologyMap (R := Rc) (k := ℂ) (M := Rc)
          (TopCat.ofHom (Point.continuousMap (Over.homMk eScheme.inv he' : Y' ⟶ Y))) (p + q) =
          𝟙 _ := by
        rw [← TopCat.singularCohomologyMap_comp, htopid]
        exact TopCat.singularCohomologyMap_id _ _
      have hx' : x = (TopCat.singularCohomologyMap (R := Rc) (k := ℂ) (M := Rc)
          (TopCat.ofHom (Point.continuousMap (Over.homMk eScheme.inv he' : Y' ⟶ Y))) (p + q)).hom
          ((TopCat.singularCohomologyMap (R := Rc) (k := ℂ) (M := Rc)
            (TopCat.ofHom (Point.continuousMap (Over.homMk eScheme.hom he : Y ⟶ Y'))) (p + q)).hom x) := by
        have h2 := congrArg (fun m => m.hom x) hcomp
        simpa using h2.symm
      rw [hx']
      exact hpres' _ hx
    · intro x hx
      exact hpres _ hx
  -- assemble
  have htop : TopCat.ofHom (Point.continuousMap (Over.homMk eScheme.hom he : Y ⟶ Y')) ≫
      TopCat.ofHom (Point.continuousMap i') = TopCat.ofHom (Point.continuousMap i) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    apply Over.OverMorphism.ext
    show (z.left ≫ eScheme.hom) ≫ i'.left = z.left ≫ i.left
    rw [Category.assoc, hfacScheme]
  have hmap : (TopCat.singularCohomologyMap (R := Rc) (k := ℂ) (M := Rc)
        (TopCat.ofHom (Point.continuousMap i)) (p + q)).hom =
      ((TopCat.singularCohomologyMap (R := Rc) (k := ℂ) (M := Rc)
        (TopCat.ofHom (Point.continuousMap (Over.homMk eScheme.hom he : Y ⟶ Y'))) (p + q)).hom).comp
      ((TopCat.singularCohomologyMap (R := Rc) (k := ℂ) (M := Rc)
        (TopCat.ofHom (Point.continuousMap i')) (p + q)).hom) := by
    rw [← htop]
    rw [TopCat.singularCohomologyMap_comp]
    rfl
  rw [hmap]
  rw [Submodule.comap_comp]
  rw [hkey]

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
