module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_representative
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_specialization
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_closure
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory


/-- Replace the flat extension of an arbitrary marked cone by one admitting
the conormal frame criterion, preserving the zero fibre class. -/
theorem regularSpecialization_changeFlat
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1) {r₁ r₀ : ℕ}
    (W : BehrendFantechiConeWitness hX hB p E r₁ r₀) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨W.V₁.total, W.V₁.proj.vcomp X.toBase⟩
    let a := b + (r₀ : ℤ) - r₁
    let d := a + (r₁ : ℤ)
    let CE := cast (congrArg (fun Z : StackOver (Spec (CommRingCat.of K)) =>
      ClosedSubstack Z.X) W.bundleEq)
      (W.presentation.cone.subcone.inverseImage W.presentation.quotient.left)
    ∀ {T' T : StackOver (Spec (CommRingCat.of K))} {i : StackOver.Hom T' T}
      {testV : StackOver.Hom V T} {c : ℕ}
      {hP : IsSeparatedDMFiniteType (StackOver.twoFibreProduct testV i)}
      (G : RefinedGysinGeometry i testV c hP), 0 ≤ d →
    let D := G.deformation
    ∀ L : ClosedSubstack D.total.X,
      L.inverseImage (D.zero.openComplement D.total).2.left =
        CE.inverseImage D.openProjection.left →
      IsFlatMorphismDMStacks ((L.inclusionOver D.total).left.vcomp D.parameter) →
    ∃ (C : ClosedSubstack V.X) (F : ClosedSubstack D.total.X),
      F.inverseImage (D.zero.openComplement D.total).2.left =
        C.inverseImage D.openProjection.left ∧
      IsFlatMorphismDMStacks ((F.inclusionOver D.total).left.vcomp D.parameter) ∧
      closedSubstackFundamentalChowClass (D.zero.toStackOver D.total) G.coneFinite
        (L.inverseImage (D.zero.inclusionOver D.total).left) d =
      closedSubstackFundamentalChowClass (D.zero.toStackOver D.total) G.coneFinite
        (F.inverseImage (D.zero.inclusionOver D.total).left) d ∧
      ∃ (P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale W.M₀) ≅ P.zero.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale W.M₁) ≅ P.neg.dual),
      (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap W.δ) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre P.differential).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor))) ∧
      ∀ (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → W.M₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation P.differential (P.iso.hom ≫ E.morphism) W.M₁ b₁ c w s)
        (_ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : W.V₁.total.toSchPseudofunctor.CoGrothendieck),
        C.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve W.δ Good ((Pseudofunctor.CoGrothendieck.map W.V₁.proj).obj y) (W.V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base := by
  intro V a d CE T' T i testV c hP G hd D L hopen hflat
  have h := W.bundle_geometry hX hB p E
  obtain ⟨C, hC, hpure, crit⟩ := regularSpecialization_chartRepresentative hX hB p E W
  have he : d = b + (r₀ : ℤ) := by omega
  have hp : ∀ x : GeometricPoint (C.toStackOver V).X, HasDimensionAt (C.toStackOver V) x d :=
    he.symm ▸ hpure
  obtain ⟨F, ho, hdim, hf⟩ := regularSpecialization_flatClosure G h.1 C d hd hp
  refine ⟨C, F, ho, hf, ?_, crit⟩
  have hp' : ∀ x : GeometricPoint (CE.toStackOver V).X, HasDimensionAt (CE.toStackOver V) x d := by
    rw [he]
    exact h.2.2.2
  have hL := regularSpecialization_flatDimension G h.1 CE d hd hp' L hopen hflat
  have eq : closedSubstackFundamentalChowClass V h.1 CE d =
      closedSubstackFundamentalChowClass V h.1 C d := by
    refine Eq.trans ?_ hC
    rw [behrendFantechiVirtualClass_eq_coneChart hX hB p E W h.1 h.2.1 h.2.2.1]
    exact (rationalChowFlatPullback_rationalChowZeroSectionGysin X hX r₁ W.M₁ W.V₁
      h.1 h.2.1 h.2.2.1 a (closedSubstackFundamentalChowClass V h.1 CE d)).symm
  rw [← stackDeformationSpecialization_closedSubstack_of_flat D h.1 G.deformationFinite
    G.coneFinite G.parameterFlat G.openFlat G.openDim d hd CE L hopen hL hflat, eq]
  exact stackDeformationSpecialization_closedSubstack_of_flat D h.1 G.deformationFinite
    G.coneFinite G.parameterFlat G.openFlat G.openDim d hd C F ho hdim hf

end HodgeAtoms.Stack
