module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_local
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_criterion
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.exists_through
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.closed_substack
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_line_comparison
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.globalTwoTermPresentation.with_dual.api

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks


/-- On the pulled-back quotient the compatible theory admits a realization tested by
the frames obtained from a covering family of conormal frames downstairs. -/
theorem exists_realizedCone_pullback_frames
    {K : Type} [Field K]
    {X X' B B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B')
    (g : StackOver.Hom X' X) (i : StackOver.Hom B' B)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ i.left)
    (lift : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{1, 0} p.left i.left g.left p'.left e))
    (baseFlat : IsRepresentableWith (HoldsViaSome @Flat) i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (F : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
    (geometry' : F.ConeHypotheses hX' hB' p' r₁ r₀)
    (compatible : E.IsBaseChangeCompatible F g.left i.left e)
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ P.zero.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ P.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre P.differential).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor))))
    (V₁' : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 r₁
      (stackFiniteLocallyFree_pullback g.left M₁))
    (Q' : BehrendFantechiQuotientPart X' hX'.1 (stackFiniteLocallyFree_pullback g.left M₀)
      (stackFiniteLocallyFree_pullback g.left M₁) (stackFiniteLocallyFree_pullbackMap g.left δ) V₁')
    (hQ' : Q'.ambient.toBase = Q'.ambientProj.vcomp X'.toBase)
    (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → M₁.carrier.val.obj (op c.point)), Prop)
    (frame : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation P.differential
      (P.iso.hom ≫ E.morphism) M₁ b₁ c w s)
    (hGood : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
      ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point)) :
    ∃ cone' : PresentationCompatibleClosedSubconeStack X' Q'.ambient.X, cone'.p = Q'.ambientProj ∧
      BfConeRealizesObstructionArrow.{0, 0} hX'.1 hB'.1 p' F cone' V₁' (Q'.bundleEq ▸ Q'.quotient).left ∧
      ∀ y : V₁'.total.toSchPseudofunctor.CoGrothendieck,
        (cone'.subcone.inverseImage (Q'.bundleEq ▸ Q'.quotient).left).objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve (N₀ := stackFiniteLocallyFree_pullback g.left M₀) (N := stackFiniteLocallyFree_pullback g.left M₁) (stackFiniteLocallyFree_pullbackMap g.left δ)
            (SquareFrame (N := M₁) e Good) ((Pseudofunctor.CoGrothendieck.map V₁'.proj).obj y)
            (V₁'.universal.1 (op y)) ∈ Scheme.fppfTopology y.base := by
  refine compatible.elim fun comparison hcomparison => ?_
  let G : StackInGroupoids.Hom X'.X X.X := g.left
  have hneg := HodgeAtoms.Stack.modulePullback_preserves_isFiniteLocallyFree
    (inducedEtaleRingedToposMorphism G hX.1 hX'.1) P.neg_locallyFree
  have hzero := HodgeAtoms.Stack.modulePullback_preserves_isFiniteLocallyFree
    (inducedEtaleRingedToposMorphism G hX.1 hX'.1) P.zero_locallyFree
  have hψ : (pullbackPresentationIso G hX.1 hX'.1 P ≪≫ comparison).hom ≫ F.morphism =
    (pullbackPresentationIso G hX.1 hX'.1 P).hom ≫
      (dmStackDerivedPullback G hX.1 hX'.1).map E.morphism ≫
        (RelativeDmCotangentDescent hX.1 hX'.1 hB.1 hB'.1 p.left p'.left G i.left e
          E.presentation F.presentation).val := by
    have compose {C : Type 2} [Category.{1} C] {A B D Z : C} (a : A ≅ B) (b : B ≅ D)
        (f : D ⟶ Z) (c : B ⟶ Z) (h : b.hom ≫ f = c) : (a ≪≫ b).hom ≫ f = a.hom ≫ c := by
      rw [Iso.trans_hom, Category.assoc, h]
    exact compose _ _ _ _ hcomparison
  have hdual := dualTermIso_compatibility hX.1 hX'.1 G δ P.zero_locallyFree P.neg_locallyFree P.differential b₀ b₁ hb
  let d₀ := dualTermIso hX.1 hX'.1 G M₀ P.zero P.zero_locallyFree b₀
  let d₁ := dualTermIso hX.1 hX'.1 G M₁ P.neg P.neg_locallyFree b₁
  have crit := exists_realizedCone_pointCriterion hX' hB' p' F geometry'
    (stackFiniteLocallyFree_pullback G M₁) (stackFiniteLocallyFree_pullback G M₀)
    (stackFiniteLocallyFree_pullbackMap G δ)
    (Y₁ := (Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing X'.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism G hX.1 hX'.1)).obj P.neg)
    (Y₀ := (Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing X'.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism G hX.1 hX'.1)).obj P.zero)
    ((Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing X'.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism G hX.1 hX'.1)).map P.differential)
    hneg hzero (pullbackPresentationIso G hX.1 hX'.1 P ≪≫ comparison) _ hψ
  refine (crit d₀ d₁ hdual V₁' Q' hQ').elim fun cone' hc' => ?_
  have hmem' := hc'.2.2
  have charts := exists_chartSquare_point_of_flat lift baseFlat
  have up := hmem' (SquareFrame (N := M₁) e Good)
  refine ⟨cone', hc'.1, hc'.2.1, up ?_ (exists_squareFrame (N := M₁) charts Good hGood)⟩
  intro c n w s hf
  obtain ⟨W, sq, w, s, hG, rfl, rfl⟩ := (squareFrame_iff (N := M₁) (Good := Good) (e := e)).mp hf
  exact IsConormalFrame.map_square hX.1 hX'.1 hB.1 hB'.1 E.presentation F.presentation P E.morphism M₁ b₁ sq w s (frame _ _ _ _ hG)

/-- Let `i : B' ⟶ B` be representable flat and let the map from `X'` to the 2-fibre product of `X`
and `B'` over `B` be representable étale. Let `E` and `F` be compatible obstruction theories on
`X` and `X'`, and present the dual complex of `E` by finite locally free modules with quotient
stack `Q`, and its pullback by the pulled-back modules with quotient stack `Q'`. Then there are
closed cones in the two quotient stacks which realize the obstruction arrows of `E` and of `F`,
such that the cone in the bundle over `X'` is the inverse image of the cone in the bundle over
`X`. -/
@[blueprint "bf_realized_cones_flat_base_change"]
theorem bfRealizedCones_flatBaseChange
    {K : Type} [Field K]
    {X X' B B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B')
    (g : StackOver.Hom X' X) (i : StackOver.Hom B' B)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ i.left)
    (lift : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{1, 0} p.left i.left g.left p'.left e))
    (baseFlat : IsRepresentableWith (HoldsViaSome @Flat) i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (geometry : E.ConeHypotheses hX hB p r₁ r₀)
    (F : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
    (geometry' : F.ConeHypotheses hX' hB' p' r₁ r₀)
    (compatible : E.IsBaseChangeCompatible F g.left i.left e)
    (M₁ M₀ : StackFiniteLocallyFreeModule X.X) (δ : M₀.carrier ⟶ M₁.carrier)
    (dualIso₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₀) ≅ (E.resolution.X 0).dual)
    (dualIso₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale M₁) ≅ (E.resolution.X (-1)).dual)
    (dualIsoEq : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ) ≫ dualIso₁.hom =
        dualIso₀.hom ≫ (MonoidalClosed.pre (E.resolution.d (-1) 0)).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor))))
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r₁ M₁)
    (Q : BehrendFantechiQuotientPart X hX.1 M₀ M₁ δ V₁)
    (hQ : Q.ambient.toBase = Q.ambientProj.vcomp X.toBase)
    (V₁' : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 r₁
      (stackFiniteLocallyFree_pullback g.left M₁))
    (Q' : BehrendFantechiQuotientPart X' hX'.1 (stackFiniteLocallyFree_pullback g.left M₀)
      (stackFiniteLocallyFree_pullback g.left M₁) (stackFiniteLocallyFree_pullbackMap g.left δ) V₁')
    (hQ' : Q'.ambient.toBase = Q'.ambientProj.vcomp X'.toBase)
    (gV : StackInGroupoids.Hom V₁'.total V₁.total)
    (over : gV.vcomp V₁.proj = V₁'.proj.vcomp g.left)
    (cartesian : IsTwoCartesian gV V₁'.proj V₁.proj g.left)
    (universal : ∀ y : V₁'.total.toSchPseudofunctor.CoGrothendieck,
      HEq (V₁.universal.1 (op ((Pseudofunctor.CoGrothendieck.map gV).obj y)))
        (V₁'.universal.1 (op y))) :
    ∃ (cone : PresentationCompatibleClosedSubconeStack X Q.ambient.X)
      (cone' : PresentationCompatibleClosedSubconeStack X' Q'.ambient.X),
      cone.p = Q.ambientProj ∧ cone'.p = Q'.ambientProj ∧
      BfConeRealizesObstructionArrow.{0, 0} hX.1 hB.1 p E cone V₁
        (Q.bundleEq ▸ Q.quotient).left ∧
      BfConeRealizesObstructionArrow.{0, 0} hX'.1 hB'.1 p' F cone' V₁'
        (Q'.bundleEq ▸ Q'.quotient).left ∧
      cone'.subcone.inverseImage (Q'.bundleEq ▸ Q'.quotient).left =
        (cone.subcone.inverseImage (Q.bundleEq ▸ Q.quotient).left).inverseImage gV := by
  have _ := cartesian
  refine (exists_presentation_withDual hX hB p E M₁ M₀ δ dualIso₀ dualIso₁ dualIsoEq).elim fun P hP => ?_
  refine hP.elim fun b₀ hb₀ => hb₀.elim fun b₁ hb => ?_
  refine (exists_realizedCone_pointCriterion hX hB p E geometry M₁ M₀ δ
    P.differential P.neg_locallyFree P.zero_locallyFree P.iso _ rfl b₀ b₁ hb V₁ Q hQ).elim fun cone hc => ?_
  have hmem := hc.2.2
  let Good := fun (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
    (w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (s : Fin n → M₁.carrier.val.obj (op c.point)) =>
    IsConormalFrame hX.1 hB.1 E.presentation P.differential (P.iso.hom ≫ E.morphism) M₁ b₁ c w s
  have hGood : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
      ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point) :=
    fun x => exists_isConormalFrame hX.1 hB.1
      (fun T t => ((sliceModel_baseChange p.left (Over.w p) hX.1 hX.2.2 hB.1).1 T t).2) E.presentation P E.morphism M₁ b₁ x
  refine (exists_realizedCone_pullback_frames hX hX' hB hB' p p' g i e lift baseFlat E F geometry' compatible
    M₁ M₀ δ P b₀ b₁ hb V₁' Q' hQ' Good (fun _ _ _ _ h => h) hGood).elim fun cone' hc' => ?_
  refine ⟨cone, cone', hc.1, hc'.1, hc.2.1, hc'.2.1, ?_⟩
  have charts := exists_chartSquare_point_of_flat lift baseFlat
  have down := hmem Good (fun _ _ _ _ h => h) hGood
  have eqn := closedSubstack_eq_inverseImage_of_criteria (N := M₁) (N₀ := M₀) e charts δ Good V₁.proj V₁'.proj gV over
    (cone.subcone.inverseImage (Q.bundleEq ▸ Q.quotient).left)
    (cone'.subcone.inverseImage (Q'.bundleEq ▸ Q'.quotient).left)
    (fun y => V₁.universal.1 (op y)) (fun y => V₁'.universal.1 (op y)) universal
  exact eqn down hc'.2.2

end HodgeAtoms.Stack
