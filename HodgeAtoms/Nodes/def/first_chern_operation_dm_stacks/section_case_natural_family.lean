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
pullback, compatibly with scalars, chart maps and morphisms of modules. -/
theorem exists_natural_etaleSectionPullbackEquiv_family {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (g : StackInGroupoids.Hom Y X)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    {C : Type w} [Category.{v} C]
    (F : C ⥤ AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (G : C ⥤ AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (t : ∀ c : C, (sectionPairPresheaf g (F.obj c) hX hY).obj (op (G.obj c)))
    (ht : ∀ c, IsIso (t c).1)
    (htr : ∀ {c' c : C} (i : c' ⟶ c),
      (sectionPairPresheaf g (F.obj c) hX hY).map (G.map i).op (t c) =
        ((sectionPairFunctor g hX hY).map (F.map i)).hom.app (op (G.obj c')) (t c')) :
    let P := Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor) (inducedEtaleRingedToposMorphism g hX hY)
    ∃ β : ∀ (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) (c : C), N.val.obj (op (F.obj c)) ≃+
        ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing Y.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hY)).obj N).val.obj (op (G.obj c)),
      (∀ (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) (c : C) (a : globalFunctions (F.obj c).V.obj) (y : N.val.obj (op (F.obj c))),
        β N c (chartRingSection X (F.obj c) a • y) =
          chartRingSection Y (G.obj c) (globalFunctionsMap (t c).1.hom a) • β N c y) ∧
      (∀ (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) {c' c : C} (i : c' ⟶ c) (y : N.val.obj (op (F.obj c))),
        β N c' (N.val.map (F.map i).op y) =
          ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing Y.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hY)).obj N).val.map (G.map i).op (β N c y)) ∧
      (∀ {M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))} (f : M ⟶ N) (c : C)
          (y : M.val.obj (op (F.obj c))),
        β N c (f.val.app (op (F.obj c)) y) = (P.map f).val.app (op (G.obj c)) (β M c y)) := by
  intro P
  have hbij (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) : ∀ c, Function.Bijective (fun x : N.val.obj (op (F.obj c)) =>
      etaleSectionPullbackPub g hX hY N (F.obj c) (G.obj c) (t c) x) := fun c => by
    have := ht c
    exact etaleSectionPullbackPub_bijective_of_isIso hX hY g hg N (F.obj c) (G.obj c) (t c)
  refine ⟨fun N c => AddEquiv.ofBijective (AddMonoidHom.mk'
    (fun x => etaleSectionPullbackPub g hX hY N (F.obj c) (G.obj c) (t c) x)
    (fun x y => etaleSectionPullbackPub_add g hX hY N (F.obj c) (G.obj c) (t c) x y)) (hbij N c),
    ?_, ?_, ?_⟩
  · intro N c a y
    exact etaleSectionPullbackPub_smul g hX hY N (F.obj c) (G.obj c) (t c) a y
  · intro N c' c i y
    change etaleSectionPullbackPub g hX hY N (F.obj c') (G.obj c') (t c') (N.val.map (F.map i).op y) =
      ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hY)).obj N).val.map (G.map i).op
          (etaleSectionPullbackPub g hX hY N (F.obj c) (G.obj c) (t c) y)
    rw [etaleSectionPullbackPub_map_chart, ← htr]
    exact etaleSectionPullbackPub_map_restrict g hX hY N (F.obj c) (G.map i) (t c) y

  · intro M N f c y
    exact etaleSectionPullbackPub_naturality_pub g hX hY f (F.obj c) (G.obj c) (t c) y

end HodgeAtoms.Stack
