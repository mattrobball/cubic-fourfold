module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_compare.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cc_comp.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_unit.paste
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.cochain_unit.identity.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.equality_iso_refl.api

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

attribute [local instance] dmModulePullback_additive
local notation "ccShape" => ComplexShape.up ℤ

/-- The localization comparisons of two equal maps agree. -/
theorem dmCochainComparisonCongr {X Z : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    {s t : StackInGroupoids.Hom Z X} (e : s = t)
    (C : CochainComplex (DifferentialStackModules X) ℤ) :
    ∃ k : ((dmModulePullback s hX hZ).mapHomologicalComplex ccShape).obj C ⟶
        ((dmModulePullback t hX hZ).mapHomologicalComplex ccShape).obj C,
      (∀ n : ℤ, k.f n = (dmModulePullbackCongr hX hZ e).hom.app (C.X n)) ∧
      (dmStackDerivedPullbackEqualityAppIso s t e hX hZ (DerivedCategory.Q.obj C)).hom ≫
        (dmCochainPullbackComparison t hX hZ).app C =
      (dmCochainPullbackComparison s hX hZ).app C ≫ DerivedCategory.Q.map k := by
  subst t
  refine ⟨𝟙 _, ?_, ?_⟩
  · intro n
    rw [dmModulePullbackCongr_def]
    rfl
  · rw [dmStackDerivedPullbackEqualityAppIso_rfl, Iso.refl_hom, Category.id_comp,
      CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm

/-- On complexes the derived comparison of a section is the termwise one. -/
theorem dmCochainSectionComparison {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {d : StackInGroupoids.Hom X Y} {g : StackInGroupoids.Hom Y X}
    (h : d.vcomp g = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (C : CochainComplex (DifferentialStackModules X) ℤ) :
    ∃ t : ((dmModulePullback d hY hX).mapHomologicalComplex ccShape).obj
        (((dmModulePullback g hX hY).mapHomologicalComplex ccShape).obj C) ⟶ C,
      (∀ n : ℤ, t.f n = (dmModulePullbackComp d g hX hY hX).hom.app (C.X n) ≫
        (dmModulePullbackCongr hX hX h).hom.app (C.X n) ≫
        (dmModulePullbackId hX).hom.app (C.X n)) ∧
      (dmDerivedPullbackSectionIso hX hY h (DerivedCategory.Q.obj C)).hom =
        ((dmStackDerivedPullback d hY hX).map ((dmCochainPullbackComparison g hX hY).app C) ≫
          (dmCochainPullbackComparison d hY hX).app
            (((dmModulePullback g hX hY).mapHomologicalComplex ccShape).obj C)) ≫
          DerivedCategory.Q.map t := by
  obtain ⟨r, hr, hr'⟩ := dmCochainComparisonId hX C
  obtain ⟨k, hk, hk'⟩ := dmCochainComparisonCongr hX hX h C
  let i := Functor.mapHomologicalComplexCompIso (dmModulePullbackComp d g hX hY hX) ccShape
  refine ⟨i.hom.app C ≫ k ≫ r, ?_, ?_⟩
  · intro n
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, hk, hr]
    rfl
  · exact cochainSectionPaste DerivedCategory.Q (i.inv.app C) k r (i.hom.app C ≫ k ≫ r)
      ((dmDerivedPullbackCompIso g d hX hY hX).app (DerivedCategory.Q.obj C)) _
      (dmStackDerivedPullbackEqualityAppIso _ _ h hX hX (DerivedCategory.Q.obj C)).hom
      ((dmDerivedPullbackIdentityIso X hX).hom.app (DerivedCategory.Q.obj C)) _
      ((dmCochainPullbackComparison (d.vcomp g) hX hX).app C)
      ((dmCochainPullbackComparison (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
        hX hX).app C)
      (dmDerivedPullbackSectionIso_hom hX hY h (DerivedCategory.Q.obj C))
      (dmCochainComparisonComp hX hY hX g d C) hk' hr' (i.inv_hom_id_app_assoc C _)

/-- A comparison of localized complexes satisfies the derived unit law when the underlying map
of complexes satisfies the unit law in each degree. -/
theorem dmCochainUnitOfSections {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {p a : StackInGroupoids.Hom Y X} {d : StackInGroupoids.Hom X Y}
    (hp : d.vcomp p = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (ha : d.vcomp a = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (C : CochainComplex (DifferentialStackModules X) ℤ)
    (θ : (dmStackDerivedPullback p hX hY).obj (DerivedCategory.Q.obj C) ≅
      (dmStackDerivedPullback a hX hY).obj (DerivedCategory.Q.obj C))
    (j : ((dmModulePullback a hX hY).mapHomologicalComplex ccShape).obj C ⟶
        ((dmModulePullback p hX hY).mapHomologicalComplex ccShape).obj C)
    (hj : θ.inv ≫ (dmCochainPullbackComparison p hX hY).app C =
      (dmCochainPullbackComparison a hX hY).app C ≫ DerivedCategory.Q.map j)
    (hu : ∀ n : ℤ, (dmModulePullback d hY hX).map (j.f n) ≫
        (dmModulePullbackComp d p hX hY hX).hom.app (C.X n) ≫
        (dmModulePullbackCongr hX hX hp).hom.app (C.X n) ≫
        (dmModulePullbackId hX).hom.app (C.X n) =
      (dmModulePullbackComp d a hX hY hX).hom.app (C.X n) ≫
        (dmModulePullbackCongr hX hX ha).hom.app (C.X n) ≫
        (dmModulePullbackId hX).hom.app (C.X n)) :
    (dmStackDerivedPullback d hY hX).mapIso θ =
      dmDerivedUnitIso hX hY inferInstance inferInstance hp ha (DerivedCategory.Q.obj C) := by
  obtain ⟨tp, htp, hp'⟩ := dmCochainSectionComparison hX hY hp C
  obtain ⟨ta, hta, ha'⟩ := dmCochainSectionComparison hX hY ha C
  rw [dmDerivedUnitIso_eq]
  refine cochainUnitPaste (dmCochainPullbackComparison d hY hX) θ
    ((dmCochainPullbackComparison p hX hY).app C) ((dmCochainPullbackComparison a hX hY).app C)
    j hj tp ta _ _ hp' ha' ?_
  apply HomologicalComplex.hom_ext
  intro n
  rw [HomologicalComplex.comp_f, htp, hta]
  exact hu n

end HodgeAtoms
