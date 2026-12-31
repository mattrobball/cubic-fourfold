module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_transport
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_difference_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree
public import HodgeAtoms.Nodes.def.stack_layer.scheme_stack_hom_t
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_criterion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.common_refinement_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public section

open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HomologicalComplex

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

open scoped AlgebraicGeometry TensorProduct

set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_idFrameRestriction {X : StackInGroupoids.{0}}
    (N : StackFiniteLocallyFreeModule X) {x y z : X.toSchPseudofunctor.CoGrothendieck}
    (r : x ⟶ y) (f : y ⟶ z) (s : N.carrier.val.obj (op z)) :
    (stackFiniteLocallyFree_pullback (𝟙 X.toSchPseudofunctor) N).carrier.val.map r.op
      (N.carrier.val.map f.op s) = (show N.carrier.val.obj (op x) from N.carrier.val.map (r ≫ f).op s) := by
  change N.carrier.val.map ((Pseudofunctor.CoGrothendieck.map (𝟙 X.toSchPseudofunctor)).map r).op
    (N.carrier.val.map f.op s) = _
  rw [Pseudofunctor.CoGrothendieck.map_id_map]
  exact (N.carrier.val.map_comp_apply f.op r.op s).symm

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_frameDifference
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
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
    (W V C : RelativeConeEmbeddingChart p.left)
    [IsAffine W.U] [IsAffine V.U] [IsAffine C.U]
    (a : NormalSheafChartChange p.left coneSchemeMapComp C W)
    (b : NormalSheafChartChange p.left coneSchemeMapComp C V)
    (n m : ℕ)
    (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
    (s : Fin n → M₁.carrier.val.obj (op W.point))
    (v : letI := V.isClosedImmersion; Fin m → Γ(V.i.conormal.obj, ⊤))
    (t : Fin m → M₁.carrier.val.obj (op V.point))
    (hw : IsConormalFrame hX.1 hB.1 E.presentation P.differential
      (P.iso.hom ≫ E.morphism) M₁ b₁ W w s)
    (hv : IsConormalFrame hX.1 hB.1 E.presentation P.differential
      (P.iso.hom ≫ E.morphism) M₁ b₁ V v t) :
    letI := W.isClosedImmersion
    letI := V.isClosedImmersion
    letI := C.isClosedImmersion
    let pt := fun (D : RelativeConeEmbeddingChart p.left)
      (q : NormalSheafChartChange p.left coneSchemeMapComp C D) =>
      (show C.point ⟶ D.point from
        (Pseudofunctor.CoGrothendieck.ι X.X.toSchPseudofunctor C.U).map
          ((q.sourceCell.hom.as.app ⟨op C.U⟩).toNatTrans.app ⟨⟨𝟙 C.U⟩⟩) ≫
          (Pseudofunctor.CoGrothendieck.map D.toSource).map
            (schemeStackHomT C.U (𝟙 C.U ≫ q.ambient.chartMap)))
    ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (r : x ⟶ C.point) [IsAffine x.base]
      (u : Γ(C.i.conormal.obj, ⊤) →ₛₗ[r.base.appTop.hom] Γ(x.base, ⊤)),
      ∃ y : M₀.carrier.val.obj (op x), δ.val.app (op x) y =
        (∑ i, (show (ringCatSheaf (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor
          X.X.isGroupoid)).obj.obj (op x) from
            u (Scheme.Modules.Hom.app (conormalSquareMap a.ambient.commutingSquare) ⊤
              (a.ambient.chartMap.pullbackSections W.i.conormal.obj ⊤ (w i)))) •
          (show M₁.carrier.val.obj (op x) from M₁.carrier.val.map (r ≫ pt W a).op (s i))) -
        (∑ i, (show (ringCatSheaf (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor
          X.X.isGroupoid)).obj.obj (op x) from
            u (Scheme.Modules.Hom.app (conormalSquareMap b.ambient.commutingSquare) ⊤
              (b.ambient.chartMap.pullbackSections V.i.conormal.obj ⊤ (v i)))) •
          (show M₁.carrier.val.obj (op x) from M₁.carrier.val.map (r ≫ pt V b).op (t i))) := by
  intro pt x r hx u
  have := C.isClosedImmersion
  let g := 𝟙 X.X.toSchPseudofunctor
  let η := inducedEtaleRingedToposMorphism g hX.1 hX.1
  have h := a.frameOnRefinement hX.1 hB.1 E.presentation P E.morphism M₁ b₁ w s hw
  have h' := b.frameOnRefinement hX.1 hB.1 E.presentation P E.morphism M₁ b₁ v t hv
  have he := dualTermIso_compatibility hX.1 hX.1 g δ P.zero_locallyFree P.neg_locallyFree
    P.differential b₀ b₁ hb
  have H := regularSpecialization_frameDifferenceAt hX.1 hB.1 E.presentation C
    (stackFiniteLocallyFree_pullbackMap g δ)
    ((Sheaf.modulePullback _ _ η).map P.differential)
    (modulePullback_preserves_isFiniteLocallyFree η P.neg_locallyFree)
    (modulePullback_preserves_isFiniteLocallyFree η P.zero_locallyFree)
    _ _ _ he _ _ _ _ h h' x r u
  obtain ⟨y, hy⟩ := H
  refine ⟨y, ?_⟩
  rw [stackFiniteLocallyFree_pullbackMap_val] at hy
  refine hy.trans ?_
  apply congrArg₂ (· - ·)
  · exact Finset.sum_congr rfl fun i _ =>
      congrArg (_ • ·) (regularSpecialization_idFrameRestriction M₁ r (pt W a) (s i))
  · exact Finset.sum_congr rfl fun i _ =>
      congrArg (_ • ·) (regularSpecialization_idFrameRestriction M₁ r (pt V b) (t i))

end HodgeAtoms.Stack
