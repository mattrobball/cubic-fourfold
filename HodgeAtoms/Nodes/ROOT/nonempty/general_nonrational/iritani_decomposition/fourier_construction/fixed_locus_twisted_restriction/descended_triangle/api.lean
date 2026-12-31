module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.first_descent.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_pullback_iso
import all HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
import all HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.cechDerivedPullbackToDm
import all HodgeAtoms.Nodes.Concepts.cech_derived_pullback_to_dm_public.presentationCechMap
import all HodgeAtoms.Nodes.Concepts.smooth_relative_cotangent_on_cech

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap

public section
namespace HodgeAtoms
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The descended evaluation square gives transitivity with the actual
cotangent differential, over any chosen absolute presentation. -/
theorem bigJFixed_descended_triangle
    {X : StackInGroupoids.{0}} {Y S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford (schemeStack Y))
    (hS : IsAlgebraicStack (schemeStack S))
    (g : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor)
    (h : (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (P : RelativeDmCotangentPresentation g)
    (L H : RelativeDmCotangentPresentation (g.vcomp h))
    (hL : L.base = schemeStackSmoothAtlas S) (hP : P.base = schemeStackSmoothAtlas Y)
    (t : StackCotangentTransitivityForComposite g h hX hY.isAlgebraicStack hS P L)
    (e : g ≫ h ≅ g.vcomp h ≫ 𝟙 _) :
    let Q := t.chartComparison
    let A : RelativeDmCotangentPresentation h :=
      ⟨L.base, P.base, Q.baseMap, Q.baseComm,
        bigJFixed_target_presentation h L.base P.base hL hP Q.baseMap Q.baseComm⟩
    let p := presentationCechMap hX hY.isAlgebraicStack P
    let ε := relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 (schemeStack Y).toSchPseudofunctor)
      (stackIdentity_isRepresentable (schemeStack Y)) A.source hY
    let ε' := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) P.source hX
    let η := inducedEtaleRingedToposMorphism g hY hX
    let F := Ringed (presentationCechMap hY hS A)
    let δ := ringedToposIsoSymm (RingedToposMorphism.leftUnitor (F.comp (Ringed p)))
    let M := dmCotangentToCechComposite hX hY.isAlgebraicStack hS P L Q
    let R := smoothPullbackToCotangentPullback hX hY.isAlgebraicStack hS P L Q t.atlasLift
    ∀ (_ : IsIso R) (_ : IsIso M) (a : RingedToposMorphism.Iso (ε.comp (Ringed p)) (η.comp ε')),
      ringedToposCotangentDescendedMap ε ε' η (Ringed p) (RingedToposMorphism.id _)
        F (F.comp (Ringed p)) a δ =
        (RelativeDmCotangentDescent hY hX hS hS h (g.vcomp h) g (𝟙 _) e A L).val ≫ M →
      ∃ r, Triangle.mk
        (RelativeDmCotangentDescent hY hX hS hS h (g.vcomp h) g (𝟙 _) e A H).val
        ((dmCotangentIdentitySquareIso hX hS (g.vcomp h) L H).inv ≫
          relativeDmCotangentChangeBaseMap h _ Q hX hY.isAlgebraicStack hS) r ∈ distTriang _ := by
  intro Q A p ε ε' η F δ M R hR hM a ha
  obtain ⟨i, hi⟩ := smoothRelativeCotangentPullbackIso hX hY hS P A p a
  let D := (RelativeDmCotangentDescent hY hX hS hS h (g.vcomp h) g (𝟙 _) e A L).val
  have get := bigJFixed_first_descent hX hY.isAlgebraicStack hS P L t D hR hM
  dsimp only [cechDerivedPullbackToDm, Functor.comp_obj, smoothAtlasCechMap] at get
  have sq := hi.trans ha
  dsimp only [p, ringedToposCotangentComplex, presentationCechMap, A, Q] at i
  have marked : ∃ j : (dmStackDerivedPullback g hY hX).obj (A.cotangentObject hY hS) ≅
      t.pullback, j.hom ≫ t.first = D := by
    have step := get i (by
      refine Eq.trans ?_ sq
      rw [bigJFixed_cech_first]
      dsimp only [descendFromCechPullback, p, ε', η, F, δ, M, D, ringedToposCotangentComplex,
        presentationCechMap, A, Q, smoothAtlasCechMap]
      all_goals rfl)
    exact ⟨step.choose, step.choose_spec.1⟩
  obtain ⟨j,hj⟩ := marked
  have tri := bigJFixed_evaluation_triangle hX hY hS g h P L H t A e (𝟙 _) j
    (hj.trans (Category.id_comp D).symm)
  rw [Category.id_comp] at tri
  exact ⟨_,tri⟩

end HodgeAtoms
