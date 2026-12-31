module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.child2
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.orthogonal_kills_hyperplane
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_representative
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_kahler_metric.real_class_agrees
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.hyperplaneCycleClass
public section
open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped BigOperators Manifold ContDiff

/- `ModuleCat ℤ` carries two `ℤ`-linear structures: the preadditive one (found by default) and the
module one `ModuleCat.Algebra.instLinear`, for which Mathlib provides `MonoidalLinear ℤ (ModuleCat ℤ)`.
Tau Ceti's cup at `k = ℤ` needs the latter (as do `HodgeAtoms.singularCohomologyGSemiring` and
`HodgeAtoms.singularCochainULiftIso` at `k = ℤ`). -/
attribute [local instance 2000] ModuleCat.Algebra.instLinear
/-- For every smooth cubic fourfold `X = V(F) ⊂ P⁵_ℂ`, where `F` is a nonzero
homogeneous cubic in six complex variables, let `h ∈ H²(X, ℤ)` be the first Chern
class of the restricted hyperplane bundle and let `h² ∈ H⁴(X, ℤ)` be its cup square.
Use the complex orientation fundamental class `[X(ℂ)]` to define
`q_ℂ(a,b) = ⟨a ∪ b, [X(ℂ)]⟩` on `H⁴(X, ℂ)`, and define `q_ℝ` on `H⁴(X, ℝ)` by
restricting `q_ℂ` along the canonical coefficient extension
`c : H⁴(X, ℝ) → H⁴(X, ℂ)`. Let `H^{2,2}(X)` be the image in `H⁴(X, ℂ)` of
closed smooth forms of type `(2,2)` under the de Rham class map. The primitive real
`(2,2)` subspace consists of the `v ∈ H⁴(X, ℝ)` for which `c(v) ∈ H^{2,2}(X)` and
`q_ℝ(v, h²) = 0`. Then `q_ℝ(v,v) > 0` for every nonzero class in that subspace.
The Hodge component is given by `HodgeAtoms.deRhamClass`. The cup pairings
and coefficient extension are the canonical ones characterized in
`intersectionPairingExists`. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann"]
theorem primitive_hodge_riemann
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let _fourfold := «def.cubic_fourfold» F hF hhom hSmooth
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
    letI : QuasiSeparated Y.hom := inferInstance
    letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
    letI : ConnectedSpace Y.left := inferInstance
    letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
      AlgebraicGeometry.ComplexPoint.connectedSpace Y
    let X := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let _cp := HodgeAtoms.cubicFourfoldComplexPoints F hF hhom
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
    let bundleData := HodgeAtoms.hyperplaneCycleClass F hF hhom hSmooth
    let L := Classical.choose bundleData
    let hL := (Classical.choose_spec bundleData).1
    letI : L.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω := hL
    let h := HodgeAtoms.integralFirstChernClass 4 (AlgebraicGeometry.ComplexPoint Y) L.Fiber
    let cup22 := fun (a : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2)
        (b : AlgebraicTopology.Singular.Cohomology ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2) ↦
      (HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 4).inv
        ((TopCat.of (AlgebraicGeometry.ComplexPoint Y)).singularCup ℤ (CategoryTheory.MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℤ ℤ)).inv
          (CategoryTheory.MonoidalCategoryStruct.leftUnitor (ModuleCat.of ℤ ℤ)).hom 2 2 4 rfl
          ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2).hom a) ((HodgeAtoms.cochainModelComparison ℤ (TopCat.of (AlgebraicGeometry.ComplexPoint Y)) 2).hom b))
    let h2 := cup22 h h
    let EU : ∀ (k : Type) [CommRing k],
        X.singularCohomology (ModuleCat.of k (ULift.{0} k)) k (ModuleCat.of k (ULift.{0} k)) 4 ≅
          X.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) 4 :=
      fun k _ ↦ (HomologicalComplex.homologyFunctor _ _ 4).mapIso (HodgeAtoms.singularCochainULiftIso k X).1
    let H4_R := X.singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) 4
    let H4_C := X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4
    let c : H4_R → H4_C := fun v ↦
      (EU ℂ).hom ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) X).1.2 4 ((EU ℝ).inv v))
    let h2_Z := (HodgeAtoms.cochainModelComparison ℤ X 4).hom h2
    let h2_R : H4_R :=
      (EU ℝ).hom ((HodgeAtoms.singularCoefficientChange (Int.castRingHom ℝ) X).1.2 4 ((EU ℤ).inv h2_Z))
    letI : IsManifold 𝓘(ℝ, Fin 4 → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y) :=
      (HodgeAtoms.underlyingRealTangent (Module.finrank ℂ (Fin 4 → ℂ)) rfl
        (AlgebraicGeometry.ComplexPoint Y)).2.1
    let H22 := (HodgeAtoms.deRhamClass (E := Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)).2 2 2
    let pairings := Classical.choose (ExistsUnique.exists (intersectionPairingExists F hF hhom hSmooth))
    let _q_C := pairings.1
    let q_R := pairings.2
    let P22_R : Set H4_R :=
      { v | c v ∈ H22 ∧ q_R v h2_R = 0 }
    ∀ (v : H4_R), v ∈ P22_R → v ≠ 0 → 0 < q_R v v := by
  intro _fourfold Y X _cp bundleData L hL h cup22 h2 EU H4_R H4_C c
    h2_Z h2_R H22 pairings _q_C q_R P22_R v hv hne
  have hspec := Classical.choose_spec
    (ExistsUnique.exists (intersectionPairingExists F hF hhom hSmooth))
  have hkill := primitiveHodgeRiemann_orthogonal_kills_hyperplane F hF hhom hSmooth v hv.2
  refine Exists.elim (primitiveHodgeRiemann_primitive_form_representative F hF hhom hSmooth)
    (fun σ hg => ?_)
  have hkill' := (congrArg (fun x ↦ X.singularCup ℝ
    (MonoidalCategory.leftUnitor (ModuleCat.of ℝ ℝ)).inv
    (MonoidalCategory.leftUnitor (ModuleCat.of ℝ ℝ)).hom 2 4 6 rfl x v)
    (primitiveFormRealClassAgrees X 2 h)).trans hkill
  refine Exists.elim (hg.2 v hv.1 hkill' hne) (fun α hs => ?_)
  refine Exists.elim (primitiveHodgeRiemann_primitive_form_positive F hF hhom hSmooth σ hg.1 α
    hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.2) (fun r hr => ?_)
  have hcl := hs.2.2.2.1
  have h1 := (hspec.1 _ _).trans hr.2
  have h2 : pairings.1 (c v) (c v) = (r : ℂ) := (congrArg₂ pairings.1 hcl.symm hcl.symm).trans h1
  have hq : ((q_R v v : ℝ) : ℂ) = (r : ℂ) := (hspec.2 v v).trans h2
  have hqr : q_R v v = r := Complex.ofReal_injective hq
  exact hqr ▸ hr.1
end
