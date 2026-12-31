module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.section_pullback_bijective

public section

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

set_option backward.isDefEq.respectTransparency false in
/-- Pullback along a family of section pairs that is compatible with chart maps and whose maps of
algebraic spaces are isomorphisms identifies the sections of a module with the sections of its
pullback, compatibly with scalars and chart maps. -/
theorem exists_etaleSectionPullbackEquiv_family {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (g : StackInGroupoids.Hom Y X)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    {C : Type w} [Category.{v} C]
    (F : C ⥤ AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (G : C ⥤ AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (t : ∀ c : C, (sectionPairPresheaf g (F.obj c) hX hY).obj (op (G.obj c)))
    (ht : ∀ c, IsIso (t c).1)
    (htr : ∀ {c' c : C} (i : c' ⟶ c),
      (sectionPairPresheaf g (F.obj c) hX hY).map (G.map i).op (t c) =
        ((sectionPairFunctor g hX hY).map (F.map i)).hom.app (op (G.obj c')) (t c')) :
    ∃ β : ∀ c : C, N.val.obj (op (F.obj c)) ≃+
        ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing Y.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hY)).obj N).val.obj (op (G.obj c)),
      (∀ (c : C) (a : globalFunctions (F.obj c).V.obj) (y : N.val.obj (op (F.obj c))),
        β c (chartRingSection X (F.obj c) a • y) =
          chartRingSection Y (G.obj c) (globalFunctionsMap (t c).1.hom a) • β c y) ∧
      (∀ {c' c : C} (i : c' ⟶ c) (y : N.val.obj (op (F.obj c))),
        β c' (N.val.map (F.map i).op y) =
          ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing Y.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hY)).obj N).val.map (G.map i).op (β c y)) := by
  have hbij : ∀ c, Function.Bijective (fun x : N.val.obj (op (F.obj c)) =>
      etaleSectionPullbackPub g hX hY N (F.obj c) (G.obj c) (t c) x) := fun c => by
    have := ht c
    exact etaleSectionPullbackPub_bijective_of_isIso hX hY g hg N (F.obj c) (G.obj c) (t c)
  refine ⟨fun c => AddEquiv.ofBijective (AddMonoidHom.mk'
    (fun x => etaleSectionPullbackPub g hX hY N (F.obj c) (G.obj c) (t c) x)
    (fun x y => etaleSectionPullbackPub_add g hX hY N (F.obj c) (G.obj c) (t c) x y)) (hbij c),
    ?_, ?_⟩
  · intro c a y
    exact etaleSectionPullbackPub_smul g hX hY N (F.obj c) (G.obj c) (t c) a y
  · intro c' c i y
    change etaleSectionPullbackPub g hX hY N (F.obj c') (G.obj c') (t c') (N.val.map (F.map i).op y) =
      ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hY)).obj N).val.map (G.map i).op
          (etaleSectionPullbackPub g hX hY N (F.obj c) (G.obj c) (t c) y)
    rw [etaleSectionPullbackPub_map_chart, ← htr]
    exact etaleSectionPullbackPub_map_restrict g hX hY N (F.obj c) (G.map i) (t c) y

end HodgeAtoms.Stack
