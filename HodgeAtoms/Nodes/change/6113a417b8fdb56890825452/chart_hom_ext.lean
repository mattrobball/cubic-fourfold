module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.ordinaryModule
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.site
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.restriction_sheafifies
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

variable {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}
  {hX : IsDeligneMumford X} {hY : IsDeligneMumford Y}

local notation "RelativeChart" => RelativeDifferentialChart (f := f) (hX := hX) (hY := hY)

/-- Two module-sheaf maps out of the chart restriction of the universal
relative differential sheaf to the ordinary module that agree on the
universal derivation values are equal. -/
@[blueprint "stack_relative_differential_chart_hom_ext"]
theorem relativeChartRestriction_homExt (c : RelativeChart)
    (g h : (relativeChartRestriction c.source.object).obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism f hY hX).structureMap).1 ⟶
        c.ordinaryModule)
    (hg : ∀ (T : c.site) (a : globalFunctions T.object.V.obj),
      (g.val.app (op T))
          ((sheafDifferentialPair (inducedEtaleRingedToposMorphism f hY hX).structureMap).2.d
            (X := op ((relativeChartSiteFunctor c.source.object).obj T))
            ((toSheafify _ (structurePresheaf X.toSchPseudofunctor)).app
              (op ((relativeChartSiteFunctor c.source.object).obj T)) a)) =
        (h.val.app (op T))
          ((sheafDifferentialPair (inducedEtaleRingedToposMorphism f hY hX).structureMap).2.d
            (X := op ((relativeChartSiteFunctor c.source.object).obj T))
            ((toSheafify _ (structurePresheaf X.toSchPseudofunctor)).app
              (op ((relativeChartSiteFunctor c.source.object).obj T)) a))) :
    g = h := by
  classical
  obtain ⟨e1, he1⟩ := relativeChartRestriction_sheafifies hX
    (V := c.source.object)
    (inducedEtaleRingedToposMorphism f hY hX).structureMap
  -- Sheafification of the structure presheaf is bijective on sections:
  -- the structure presheaf is already a sheaf for a Deligne-Mumford stack.
  have hsurj : ∀ (T : c.site), Function.Surjective
      ((toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)).app
        (op ((relativeChartSiteFunctor c.source.object).obj T))) := by
    intro T
    have hsh : Presheaf.IsSheaf (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor) :=
      (Presheaf.isSheaf_iff_isSheaf_forget
        (J := etaleTopology X.toSchPseudofunctor)
        (P' := structurePresheaf X.toSchPseudofunctor)
        (s := (forget₂ CommRingCat RingCat) ⋙ forget RingCat)).2
        ((Presheaf.isSheaf_iff_isSheaf_forget
          (J := etaleTopology X.toSchPseudofunctor)
          (P' := structurePresheaf X.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)
          (s := forget RingCat)).1 (structurePresheaf_isSheaf X))
    have : IsIso (toSheafify (etaleTopology X.toSchPseudofunctor)
        (structurePresheaf X.toSchPseudofunctor)) :=
      CategoryTheory.isIso_toSheafify _ hsh
    exact (ConcreteCategory.bijective_of_isIso _).2
  suffices hgg : e1.inv ≫ g = e1.inv ≫ h by
    have hh := congrArg (fun k => e1.hom ≫ k) hgg
    rwa [← Category.assoc, Iso.hom_inv_id, Category.id_comp, ← Category.assoc,
      Iso.hom_inv_id, Category.id_comp] at hh
  let adj := PresheafOfModules.sheafificationAdjunction
    (R := ⟨_, chartRealizationStructureRingPresheaf_isSheaf c.source.object.V⟩)
    (𝟙 (chartRealizationStructureRingPresheaf
      (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat))
  refine (Equiv.bijective (adj.homEquiv _ _)).1 ?_
  ext T m
  -- Agreement on derivation values: transfer through `e1` and the hypothesis.
  have hmem : ∀ x : ((structureSheafCommRing X.toSchPseudofunctor).obj.obj
        (op ((relativeChartSiteFunctor c.source.object).obj T.unop))),
      (adj.homEquiv _ _ (e1.inv ≫ g)).app T
          ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
            (inducedEtaleRingedToposMorphism f hY hX).structureMap.hom).d
            (X := op ((relativeChartSiteFunctor c.source.object).obj T.unop)) x) =
        (adj.homEquiv _ _ (e1.inv ≫ h)).app T
          ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
            (inducedEtaleRingedToposMorphism f hY hX).structureMap.hom).d
            (X := op ((relativeChartSiteFunctor c.source.object).obj T.unop)) x) := by
    intro x
    obtain ⟨a, ha⟩ := hsurj T.unop x
    have key : ∀ k : (relativeChartRestriction c.source.object).obj
        (sheafDifferentialPair
          (inducedEtaleRingedToposMorphism f hY hX).structureMap).1 ⟶ c.ordinaryModule,
        (adj.homEquiv _ _ (e1.inv ≫ k)).app T
            ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
              (inducedEtaleRingedToposMorphism f hY hX).structureMap.hom).d
              (X := op ((relativeChartSiteFunctor c.source.object).obj T.unop)) x)
          = (k.val.app (op T.unop))
              ((sheafDifferentialPair
                (inducedEtaleRingedToposMorphism f hY hX).structureMap).2.d
                (X := op ((relativeChartSiteFunctor c.source.object).obj T.unop)) x) := by
      intro k
      have hcomp : e1.hom ≫ (e1.inv ≫ k) = k := by
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      have hunit : ((adj.unit.app (relativeChartDifferentialPresheaf
            c.source.object
            (inducedEtaleRingedToposMorphism f hY hX).structureMap)).app T)
            ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
              (inducedEtaleRingedToposMorphism f hY hX).structureMap.hom).d
              (X := op ((relativeChartSiteFunctor c.source.object).obj T.unop)) x)
          = (e1.hom.val.app (op T.unop))
              ((sheafDifferentialPair
                (inducedEtaleRingedToposMorphism f hY hX).structureMap).2.d
                (X := op ((relativeChartSiteFunctor c.source.object).obj T.unop)) x) :=
        (he1 T.unop x).symm
      simp only [Adjunction.homEquiv_apply]
      show ((e1.inv ≫ k).val.app T)
          (((adj.unit.app (relativeChartDifferentialPresheaf
            c.source.object
            (inducedEtaleRingedToposMorphism f hY hX).structureMap)).app T)
            ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
              (inducedEtaleRingedToposMorphism f hY hX).structureMap.hom).d
              (X := op ((relativeChartSiteFunctor c.source.object).obj T.unop)) x))
        = (k.val.app (op T.unop))
            ((sheafDifferentialPair
              (inducedEtaleRingedToposMorphism f hY hX).structureMap).2.d
              (X := op ((relativeChartSiteFunctor c.source.object).obj T.unop)) x)
      rw [hunit]
      show ((e1.inv ≫ k).val.app T)
          ((e1.hom.val.app (op T.unop))
            ((sheafDifferentialPair
              (inducedEtaleRingedToposMorphism f hY hX).structureMap).2.d
              (X := op ((relativeChartSiteFunctor c.source.object).obj T.unop)) x))
        = (k.val.app (op T.unop))
            ((sheafDifferentialPair
              (inducedEtaleRingedToposMorphism f hY hX).structureMap).2.d
              (X := op ((relativeChartSiteFunctor c.source.object).obj T.unop)) x)
      exact congrArg (fun φ => (φ.val.app (op T.unop))
        ((sheafDifferentialPair
          (inducedEtaleRingedToposMorphism f hY hX).structureMap).2.d
          (X := op ((relativeChartSiteFunctor c.source.object).obj T.unop)) x)) hcomp
    rw [key g, key h, ← ha]
    exact hg T.unop a
  -- Sectionwise generation by derivation values (Kähler differentials are
  -- generated by the universal derivation), with scalars transferred to the
  -- chart ring through surjectivity of sheafification.
  have hspan : Submodule.span
      ((structureSheafCommRing X.toSchPseudofunctor).obj.obj
        (op ((relativeChartSiteFunctor c.source.object).obj T.unop)))
      ((Set.range (fun x =>
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
          (inducedEtaleRingedToposMorphism f hY hX).structureMap.hom).d
          (X := op ((relativeChartSiteFunctor c.source.object).obj T.unop)) x)) :
      Set ↥(CommRingCat.KaehlerDifferential
        ((inducedEtaleRingedToposMorphism f hY hX).structureMap.hom.app
          (op ((relativeChartSiteFunctor c.source.object).obj T.unop))))) = ⊤ :=
    by
    letI := ((inducedEtaleRingedToposMorphism f hY hX).structureMap.hom.app
      (op ((relativeChartSiteFunctor c.source.object).obj T.unop))).hom.toAlgebra
    exact KaehlerDifferential.span_range_derivation _ _
  have htop : (m : ↥(CommRingCat.KaehlerDifferential
        ((inducedEtaleRingedToposMorphism f hY hX).structureMap.hom.app
          (op ((relativeChartSiteFunctor c.source.object).obj T.unop))))) ∈ Submodule.span
      ((structureSheafCommRing X.toSchPseudofunctor).obj.obj
        (op ((relativeChartSiteFunctor c.source.object).obj T.unop)))
      ((Set.range (fun x =>
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
          (inducedEtaleRingedToposMorphism f hY hX).structureMap.hom).d
          (X := op ((relativeChartSiteFunctor c.source.object).obj T.unop)) x)) :
      Set ↥(CommRingCat.KaehlerDifferential
        ((inducedEtaleRingedToposMorphism f hY hX).structureMap.hom.app
          (op ((relativeChartSiteFunctor c.source.object).obj T.unop))))) := by
    rw [hspan]
    exact Set.mem_univ _
  refine Submodule.span_induction (p := fun
    (y : ↥(CommRingCat.KaehlerDifferential
      ((inducedEtaleRingedToposMorphism f hY hX).structureMap.hom.app
        (op ((relativeChartSiteFunctor c.source.object).obj T.unop))))) _ =>
    (adj.homEquiv _ _ (e1.inv ≫ g)).app T y =
      (adj.homEquiv _ _ (e1.inv ≫ h)).app T y) ?mem ?zero ?add ?smul htop
  · rintro _ ⟨x, rfl⟩
    exact hmem x
  · show (adj.homEquiv _ _ (e1.inv ≫ g)).app T
        (0 : ↥((relativeChartDifferentialPresheaf c.source.object
          (inducedEtaleRingedToposMorphism f hY hX).structureMap).obj T)) =
      (adj.homEquiv _ _ (e1.inv ≫ h)).app T
        (0 : ↥((relativeChartDifferentialPresheaf c.source.object
          (inducedEtaleRingedToposMorphism f hY hX).structureMap).obj T))
    rw [map_zero, map_zero]
  · intro y₁ y₂ _ _ ih1 ih2
    let y₁' : ↥((relativeChartDifferentialPresheaf c.source.object
          (inducedEtaleRingedToposMorphism f hY hX).structureMap).obj T) := y₁
    let y₂' : ↥((relativeChartDifferentialPresheaf c.source.object
          (inducedEtaleRingedToposMorphism f hY hX).structureMap).obj T) := y₂
    have ih1' : ((adj.homEquiv _ _ (e1.inv ≫ g)).app T).hom y₁' =
        ((adj.homEquiv _ _ (e1.inv ≫ h)).app T).hom y₁' := ih1
    have ih2' : ((adj.homEquiv _ _ (e1.inv ≫ g)).app T).hom y₂' =
        ((adj.homEquiv _ _ (e1.inv ≫ h)).app T).hom y₂' := ih2
    show ((adj.homEquiv _ _ (e1.inv ≫ g)).app T).hom (y₁' + y₂') =
        ((adj.homEquiv _ _ (e1.inv ≫ h)).app T).hom (y₁' + y₂')
    rw [map_add, map_add, ih1', ih2']
  · intro r y _ ih
    obtain ⟨a, ha⟩ := hsurj T.unop r
    let a' : ↥((chartRealizationStructureRingPresheaf
                (ofAlgSpace c.source.object.V).toSchPseudofunctor ⋙
                  forget₂ CommRingCat RingCat).obj T) := a
    let y' : ↥((relativeChartDifferentialPresheaf c.source.object
          (inducedEtaleRingedToposMorphism f hY hX).structureMap).obj T) := y
    have ha' : ((toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app
          (op ((relativeChartSiteFunctor c.source.object).obj T.unop)) a') = r := ha
    have ih' : ((adj.homEquiv _ _ (e1.inv ≫ g)).app T).hom y' =
        ((adj.homEquiv _ _ (e1.inv ≫ h)).app T).hom y' := ih
    have hsmul : ∀ k : (relativeChartRestriction c.source.object).obj
        (sheafDifferentialPair
          (inducedEtaleRingedToposMorphism f hY hX).structureMap).1 ⟶ c.ordinaryModule,
        (adj.homEquiv _ _ (e1.inv ≫ k)).app T (r • y) =
          (adj.homEquiv _ _ (e1.inv ≫ k)).app T (a' • y') := by
      intro k
      congr 1
      let b : ↥((structureSheafCommRing X.toSchPseudofunctor).obj.obj
          (op ((relativeChartSiteFunctor c.source.object).obj T.unop))) := (toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app
          (op ((relativeChartSiteFunctor c.source.object).obj T.unop)) a'
      have hb : b = r := ha'
      show r • y = b • y
      rw [hb]
    rw [hsmul g, hsmul h]
    show ((adj.homEquiv _ _ (e1.inv ≫ g)).app T).hom (a' • y') =
      ((adj.homEquiv _ _ (e1.inv ≫ h)).app T).hom (a' • y')
    rw [map_smul, map_smul]
    exact congrArg (fun w => a' • w) ih'

end HodgeAtoms.Stack
