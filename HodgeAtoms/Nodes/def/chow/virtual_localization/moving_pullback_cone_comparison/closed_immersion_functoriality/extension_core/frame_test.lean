module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fixed_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_dm
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_local
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.base_change
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
/-- Membership in the resolution cone can be tested fppf locally in any fixed affine-source frame. -/
theorem coneSpecialization_frameTest
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (ι : DerivedCategory.Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
        (i₀ := -1) (i₁ := 0) (E.resolution.d (-1) 0) (by decide)) ≅
      DerivedCategory.Q.obj E.resolution)
    (D : ClosedSubstack W.V₁.total)
    (crit : ∀ (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → W.M₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation (E.resolution.d (-1) 0) (ι.hom ≫ E.morphism) W.M₁ W.dualIso₁ c w s)
        (_ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : W.V₁.total.toSchPseudofunctor.CoGrothendieck),
        D.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve W.δ Good ((Pseudofunctor.CoGrothendieck.map W.V₁.proj).obj y) (W.V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base)
    (c : RelativeConeEmbeddingChart p.left) [IsAffine c.U] (n : ℕ)
    (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
    (s : Fin n → W.M₁.carrier.val.obj (op c.point))
    (hw : IsConormalFrame hX.1 hB.1 E.presentation (E.resolution.d (-1) 0)
      (ι.hom ≫ E.morphism) W.M₁ W.dualIso₁ c w s)
    (y : W.V₁.total.toSchPseudofunctor.CoGrothendieck)
    (φ : (Pseudofunctor.CoGrothendieck.map W.V₁.proj).obj y ⟶ c.point) :
    D.objects.prop ⟨op y.base⟩ y.fiber ↔
      ∃ R ∈ Scheme.fppfTopology y.base, ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ y.base), R f →
        ConePointEquationAt c w W.δ s
          (restrictPointMap ((Pseudofunctor.CoGrothendieck.map W.V₁.proj).obj y) f ≫ φ)
          (W.M₁.carrier.val.map (restrictPointMap ((Pseudofunctor.CoGrothendieck.map W.V₁.proj).obj y) f).op
            (W.V₁.universal.1 (op y))) := by
  let P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution) :=
    RingedSiteGlobalTwoTermPresentation.mk
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
      (E := DerivedCategory.Q.obj E.resolution)
      _ _ (E.resolution.d (-1) 0) E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero ι
  let Good := IsConormalFrame hX.1 hB.1 E.presentation P.differential
    (P.iso.hom ≫ E.morphism) W.M₁ W.dualIso₁
  have hbase := (sliceModel_baseChange (M := X) p.left (Over.w p) hX.1 hX.2.2 hB.1).1
  have cov := exists_isConormalFrame hX.1 hB.1 (fun T t => (hbase T t).2)
    E.presentation P E.morphism W.M₁ W.dualIso₁
  refine (crit Good (fun _ _ _ _ h => h) cov y).trans ⟨?_, ?_⟩
  · intro hm
    exact regularSpecialization_fixedLift hX hB p E W.geometry.ranks W.M₁ W.M₀ W.δ P
      W.dualIso₀ W.dualIso₁ W.dualIsoEq W.V₁.rank_eq Good (fun _ _ _ _ h => h) cov
      c n w s hw (regularSpecialization_chartDM hX c.toSource c.etale) _ _ φ hm
  · rintro ⟨R, hR, he⟩
    refine Scheme.fppfTopology.superset_covering ?_ hR
    intro T f hf
    apply (conePointSieve_apply (δ := W.δ) (Good := Good)
      (x := (Pseudofunctor.CoGrothendieck.map W.V₁.proj).obj y) (m := W.V₁.universal.1 (op y)) f).mpr
    exact ⟨c, n, w, s, hw, restrictPointMap ((Pseudofunctor.CoGrothendieck.map W.V₁.proj).obj y) f ≫ φ, he f hf⟩

end HodgeAtoms.Stack
