module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_descent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.fibre_cohomology
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapAbsoluteSquareAmplitude
import HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_pullback_to_dm.homology_neg_one
import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_unique
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded

public section
open CategoryTheory Limits Pretriangulated AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- For equivariant relative and cotangent arrows over a smooth base, their homotopy pullback admits an action descent and a bounded above linearized quasi-coherent model with both projections equivariant. -/
theorem stableMapEquivariantFibreModel
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β) :
    letI := degreeStableMapProperty_isClosed Y n β
    let S := Spec (CommRingCat.of ℂ)
    let M := stableMapDMRealization Y n β
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let a := act.descendedAction
    let projection := groupSchemeActionProjectionPseudofunctor T.X M
    ∀ {B : StackInGroupoids.{0}} (g : StackInGroupoids.Hom M.X B)
      (h : StackInGroupoids.Hom B (schemeStack S)) (hf : M.toBase = g.vcomp h)
      (hM : IsDeligneMumford M.X) (hB : IsAlgebraicStack B) (hS : IsAlgebraicStack base.X)
      (rel : RelativePerfectObstructionTheory g hM hB) (pF : RelativeDmCotangentPresentation M.toBase)
      (trans : StackCotangentTransitivityForComposite g h hM hB hS rel.presentation (hf ▸ pF))
      (hsmooth : SmoothAlgebraicStackOfDimension (⟨B,h⟩ : StackOver S) ((n : ℤ) - 3))
      (actS : DmStackGroupAction (G := T.X) base.X base.toBase)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase a actS)
      (hG : IsDeligneMumford (groupSchemeActionProduct T.X M).X)
      (hGS : IsAlgebraicStack (groupSchemeActionProduct T.X base).X)
      (et : (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hM hS =
        pF.cotangentObject hM hS)
      (hTriple : IsDeligneMumford (tripDom (G := T.X) M.toBase))
      (dE : EquivariantActionGroupoidDescent S T.X hM a (DerivedCategory.Q.obj rel.resolution)
        hG (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _))
      (dL : EquivariantActionGroupoidDescent S T.X hM a
        (rel.presentation.cotangentObject hM hB) hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _)),
      IsEquivariantDerivedHom hM a dE dL rel.morphism →
      (∀ P : RelativeDmCotangentPresentation m.onProduct,
        IsEquivariantDerivedHom hM a
          (dmCotangentActionDescent m hM hS hG hGS pF P (inferInstance : Flat T.X.hom) hTriple)
          dL (eqToHom et.symm ≫ relativeDmCotangentChangeBaseMap h _ trans.chartComparison hM hB hS)) →
      ∃ (K : DerivedCategory (DifferentialStackModules M.X))
      (i : K ⟶ DerivedCategory.Q.obj rel.resolution)
      (u : K ⟶ (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hM hS)
      (δ : rel.presentation.cotangentObject hM hB ⟶ K⟦(1 : ℤ)⟧)
      (desc : EquivariantActionGroupoidDescent S T.X hM a K hG (smallEtaleHasDerivedCategory _)
        hTriple (smallEtaleHasDerivedCategory _))
      (C : CochainComplex (DifferentialStackModules M.X) ℤ)
      (linearization : ∀ j : ℤ, DmStackModuleLinearization S T.X hM a hG hTriple (C.X j))
      (naturality : ∀ j : ℤ,
        (dmModulePullback projection hM hG).map (C.d j (j + 1)) ≫
            (linearization (j + 1)).lin.hom =
          (linearization j).lin.hom ≫ (dmModulePullback a.smul hM hG).map (C.d j (j + 1)))
      (marking : DerivedCategory.Q.obj C ≅ K),
      (∀ j, (SheafOfModules.isQuasicoherent
        (ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))) (C.X j)) ∧
      (∃ j : ℤ, C.IsStrictlyLE j) ∧
      CochainPresentationCompatSquare hM a hG hTriple desc C linearization naturality marking ∧
      Triangle.mk (biprod.lift i u) (biprod.desc rel.morphism
        (-(relativeDmCotangentChangeBaseMap h _ trans.chartComparison hM hB hS))) δ ∈ distTriang _ ∧
      IsEquivariantDerivedHom hM a desc dE i ∧
      (∀ P : RelativeDmCotangentPresentation m.onProduct,
        IsEquivariantDerivedHom hM a desc
          (dmCotangentActionDescent m hM hS hG hGS pF P (inferInstance : Flat T.X.hom) hTriple)
          (u ≫ eqToHom et)) := by
  intro S M base a projection B g h hf hM hB hS rel pF trans hsmooth actS m hG hGS et hTriple
    dE dL hφ hr
  let r := relativeDmCotangentChangeBaseMap h _ trans.chartComparison hM hB hS
  refine (distinguished_cocone_triangle₁ (biprod.desc rel.morphism (-r))).elim fun K hw => ?_
  refine hw.elim fun w hd => ?_
  refine hd.elim fun δ ht => ?_
  let i := w ≫ biprod.fst
  let u := w ≫ biprod.snd
  have hw : biprod.lift i u = w := by
    ext <;> simp [i, u]
  rw [← hw] at ht
  have hp := stableMapAbsoluteSquareAmplitude Y n β g h hf hM hB hS rel pF trans hsmooth
    K i u δ ht
  have hz : IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj trans.pullback) := by
    rw [trans.pullback_eq]
    exact smoothRelativeCotangentPullbackToDm_homologyNegOne_isZero g h hM hB hS hsmooth.2.1
      rel.presentation _ _ _ trans.atlasLift
  have htrans : Triangle.mk trans.first r trans.transitivity ∈ distTriang _ := by
    apply (rotate_distinguished_triangle _).2
    apply (rotate_distinguished_triangle _).2
    have hd := trans.distinguished
    rw [trans.middle_eq, trans.boundary_eq] at hd
    exact hd
  have hm := stableMapFibreCohomology i u rel.morphism r δ ht trans.first trans.transitivity
    htrans hz rel.epiHMinus1 (perfectAmplitudeComplex_qc_bounded hM K hp).2
  refine hGS.nonempty_smoothAtlas.elim fun atlas => ?_
  let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := m.onProduct) hG hGS atlas
  let d := dmCotangentActionDescent (X := M) (Y := base) m hM hS hG hGS pF P
    (inferInstance : Flat T.X.hom) hTriple
  have hfib :=
    stableMapFibreForDescent Y T hT n β act hM hG hTriple K _ _ _ _ et dE d dL i u
      rel.morphism r δ ht hm hp hφ (hr P)
  refine hfib.elim fun i' h₁ => ?_
  refine h₁.elim fun u' h₂ => ?_
  refine h₂.elim fun δ' h₃ => ?_
  refine h₃.elim fun desc h₄ => ?_
  refine h₄.elim fun C h₅ => ?_
  refine h₅.elim fun lin h₆ => ?_
  refine h₆.elim fun nat h₇ => ?_
  refine h₇.elim fun mark hm' => ?_
  refine ⟨K, i', u', δ', desc, C, lin, nat, mark, hm'.1, hm'.2.1, hm'.2.2.1,
    hm'.2.2.2.1, hm'.2.2.2.2.1, ?_⟩
  have eu := hm'.2.2.2.2.2
  intro P'
  obtain ⟨α, hα, _⟩ := dmCotangentTorusLinearizationUnique (X := M) (Y := base) m hM hS
    hG hGS pF (inferInstance : Flat T.X.hom)
  apply (isEquivariantDerivedHom_iff ..).mpr
  have he := (isEquivariantDerivedHom_iff ..).mp eu
  dsimp only [d] at he
  rw [dmCotangentActionDescent_descentIso, hα P] at he
  rw [dmCotangentActionDescent_descentIso, hα P']
  exact he

end HodgeAtoms
