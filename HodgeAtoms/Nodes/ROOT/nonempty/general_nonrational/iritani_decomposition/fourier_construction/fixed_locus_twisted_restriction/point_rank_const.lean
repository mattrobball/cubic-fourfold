module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_rank
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_rank_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_family_const
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_pullback
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Kb(" U "," t ")" => AlgebraicClosure ↥(Scheme.residueField U t)
local notation "gm(" U "," t ")" =>
  (Spec.map (CommRingCat.ofHom (algebraMap ↥(Scheme.residueField U t)
    (AlgebraicClosure ↥(Scheme.residueField U t)))) ≫ Scheme.fromSpecResidueField U t)
local notation "St(" X ")" => StackInGroupoids.toSchPseudofunctor X

variable {Q : StackInGroupoids.{0}}

/-- On a stack whose space of points is connected, a complex perfect of amplitude in `[-1, 0]`
has the same rank at all geometric points. -/
theorem bigJFixed_point_rank_const (hQ : IsDeligneMumford Q) [ConnectedSpace (StackPoints Q)]
    {A : D[Q]} (hA : PerfectAmplitudeComplex Q hQ A) (x y : GeometricPoint Q) :
    bigJFixed_point_rank hQ x A = bigJFixed_point_rank hQ y A := by
  let r : ∀ z : Q.toSchPseudofunctor.CoGrothendieck, z.base → ℤ := fun z t =>
    bigJFixed_point_rank hQ (GeometricPoint.mk Kb(z.base,t)
      ((schemeStackMap gm(z.base,t)).vcomp (projectiveBundlePoint z))) A
  have loc : ∀ z, IsLocallyConstant (r z) := by
    intro z
    have l := bigJFixed_scheme_point_rank (schemeStack_isDeligneMumford z.base)
      (perfectAmplitudeComplex_dmPullback (projectiveBundlePoint z) hQ
        (schemeStack_isDeligneMumford z.base) hA)
    have e : r z = fun t : z.base => bigJFixed_point_rank (schemeStack_isDeligneMumford z.base)
        (GeometricPoint.mk Kb(z.base,t) (schemeStackMap gm(z.base,t)))
        ((dmStackDerivedPullback (projectiveBundlePoint z) hQ
          (schemeStack_isDeligneMumford z.base)).obj A) := by
      funext t
      exact (bigJFixed_point_rank_pullback hQ (schemeStack_isDeligneMumford z.base)
        (projectiveBundlePoint z)
        (GeometricPoint.mk Kb(z.base,t) (schemeStackMap gm(z.base,t))) A).symm
    rw [e]
    exact l
  obtain ⟨ρ, hρ⟩ := bigJFixed_test_family_const r
    (fun y' y b φ t => bigJFixed_test_rank_hom hQ hA y' y b φ t) loc
  have val : ∀ x : GeometricPoint Q, bigJFixed_point_rank hQ x A = ρ := by
    intro x
    let S := Spec (CommRingCat.of x.K)
    let z : Q.toSchPseudofunctor.CoGrothendieck :=
      ⟨S, (Pseudofunctor.yonedaEvaluation Q.toSchPseudofunctor S).obj x.point⟩
    let t : S := IsLocalRing.closedPoint x.K
    have h₁ : bigJFixed_point_rank hQ (GeometricPoint.mk Kb(S,t)
        ((schemeStackMap gm(S,t)).vcomp (projectiveBundlePoint z))) A = ρ := hρ z t
    have α : @Iso (St(schemeStack S) ⟶ St(Q)) _ (projectiveBundlePoint z) x.point :=
      (Pseudofunctor.yonedaUnitIsoApp Q.toSchPseudofunctor S x.point).symm
    let f : St(schemeStack (Spec (CommRingCat.of Kb(S,t)))) ⟶ St(schemeStack S) :=
      schemeStackMap gm(S,t)
    have h₂ : bigJFixed_point_rank hQ (GeometricPoint.mk Kb(S,t)
        ((schemeStackMap gm(S,t)).vcomp (projectiveBundlePoint z))) A =
        bigJFixed_point_rank hQ (GeometricPoint.mk Kb(S,t)
          ((schemeStackMap gm(S,t)).vcomp x.point)) A :=
      bigJFixed_point_rank_cell hQ hA (Bicategory.whiskerLeftIso f α)
    have h₃ : bigJFixed_point_rank hQ (GeometricPoint.mk Kb(S,t)
        ((schemeStackMap gm(S,t)).vcomp x.point)) A = bigJFixed_point_rank hQ x A :=
      bigJFixed_point_rank_extend hQ hA x (GeometricPoint.mk Kb(S,t) (schemeStackMap gm(S,t)))
    exact h₃.symm.trans (h₂.symm.trans h₁)
  rw [val x, val y]

end HodgeAtoms.Stack
