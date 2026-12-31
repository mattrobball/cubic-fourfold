module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_representative
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_pairing
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_evaluation
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.right_identity
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.right_evaluation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.right_section
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks
set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_rightScalar {X B : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor} (W : RelativeConeEmbeddingChart p)
    {n l : ℕ} (i h : Fin l) :
    let Z := (normalSheafChartEtaleObject W).object
    let pt := Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)
    ∀ r : globalFunctions Z.V.obj,
      ((toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor)).app
        (op Z)).hom r = (if Sum.inr h = (Sum.inr i : Fin n ⊕ Fin l) then 1 else 0) →
      r.1 pt = if i = h then (1 : Γ(W.U, ⊤)) else 0 := by
  intro Z pt r eq
  have hc := Presheaf.isSheaf_of_isSheaf_comp (etaleTopology X.toSchPseudofunctor)
    (structurePresheaf X.toSchPseudofunctor) (forget₂ CommRingCat RingCat) (structurePresheaf_isSheaf X)
  rw [← isoSheafify_hom _ hc] at eq
  have hq : r = if i = h then 1 else 0 := by
    apply (ConcreteCategory.bijective_of_isIso ((isoSheafify _ hc).hom.app (op Z))).injective
    by_cases hi : i = h
    · subst h
      rw [ite_eq_left rfl] at eq ⊢
      exact eq.trans (map_one _).symm
    · rw [ite_eq_right hi]
      rw [ite_eq_right (fun e => hi (Sum.inr.inj e).symm)] at eq
      exact eq.trans (map_zero _).symm
  have he := congrArg (representedGlobalSectionsEvaluation W.U) hq
  rw [representedGlobalSectionsEvaluation_apply] at he
  refine he.trans ?_
  split <;> first | exact map_one _ | exact map_zero _

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_rightPair {X B : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (W : RelativeConeEmbeddingChart p)
    (N A : StackFiniteLocallyFreeModule X) (Y P : DifferentialStackModules X) (g : Y ⟶ P) :
    let U := stackFiniteLocallyFree_pullback (𝟙 X.toSchPseudofunctor) N
    let R := SheafOfModules.restrictScalars.{1} (structureSheafComparison X).hom
    ∀ (ε : R.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅ P)
      (a : R.obj (stackFiniteLocallyFree_toEtale A) ≅ Y.dual)
      (j : U.carrier ⟶ A.carrier)
      (eu : R.obj (stackFiniteLocallyFree_toEtale U) ≅ R.obj (stackFiniteLocallyFree_toEtale N))
      (_heu : ∀ (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor U.carrier Z)),
      ∃ t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z),
        eu.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection U (op Z) s) =
          stackFiniteLocallyFree_toEtaleSection N (op Z) t ∧
        ∀ j, HEq (s.1 j) (t.1 j))
      (d : R.obj (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅
        (R.obj (stackFiniteLocallyFree_toEtale N)).dual)
      (q : ∀ U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_dual N).carrier U) →
        ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier U) → globalFunctions U.V.obj)
      (_hd : (∀ (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
          (S : ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_dual N).carrier U))
          (T : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier U)) (j : U.V.obj.Elements),
        let y := etaleElemToCoGroth U j
        let s := S.1 j
        let t := T.1 j
        (q U S T).1 j = (𝟙_ y.base.Modules).unitHomEquivTop
        ((λ_ (𝟙_ y.base.Modules)).inv ≫ (((N.pullback y).obj.unitHomEquivTop.symm
        (((Scheme.Modules.pullbackId y.base).hom.app (N.pullback y).obj).val.app (op ⊤)
          ((N.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) t))) ⊗ₘ
        (((stackFiniteLocallyFree_dual N).pullback y).obj.unitHomEquivTop.symm
        (((Scheme.Modules.pullbackId y.base).hom.app ((stackFiniteLocallyFree_dual N).pullback y).obj).val.app (op ⊤)
          (((stackFiniteLocallyFree_dual N).pullbackIso y).hom.app (op (Over.mk (𝟙 y))) s)))) ≫ flfEval (N.pullback y))) ∧
      ∀ (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (S : ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_dual N).carrier U))
        (T : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier U)),
        evaluateSheafDualSection (structureSheafCommRing X.toSchPseudofunctor)
          (R.obj (stackFiniteLocallyFree_toEtale N)) U
          (stackFiniteLocallyFree_toEtaleSection N (op U) T)
          (d.hom.val.app (op U)
            (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_dual N) (op U) S)) =
        ((toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor)).app
          (op U)).hom (q U S T))
      (_pair : ∀ (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (v : (R.obj (stackFiniteLocallyFree_toEtale U)).val.obj (op Z))
        (t : Y.val.obj (op Z)),
        evaluateSheafDualSection (structureSheafCommRing X.toSchPseudofunctor)
          Y Z t
          (a.hom.val.app (op Z) ((R.map (stackFiniteLocallyFree_toEtaleMap j)).val.app (op Z) v)) =
        evaluateSheafDualSection (structureSheafCommRing X.toSchPseudofunctor)
          (R.obj (stackFiniteLocallyFree_toEtale N)) Z (eu.hom.val.app (op Z) v)
          (d.hom.val.app (op Z) (ε.inv.val.app (op Z) (g.val.app (op Z) t)))),
    let Z := (normalSheafChartEtaleObject W).object
    let z := W.point
    let pt := Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)
    let D := stackFiniteLocallyFree_dual N
    ∀ {n l : ℕ} (c : Module.Basis (Fin l) Γ(z.base, ⊤) (U.carrier.val.obj (op z)))
      (y : Fin n ⊕ Fin l → Y.val.obj (op Z))
      (ub : Fin n ⊕ Fin l → ModuleCat.sectionsSubmodule (etaleSectionsFunctor A.carrier Z)),
      (∀ i, (ub (.inr i)).1 pt = j.val.app (op z) (c i)) →
      (∀ i h, evaluateSheafDualSection (structureSheafCommRing X.toSchPseudofunctor) Y Z
        (y h) (a.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection A (op Z) (ub i))) =
          if i = h then 1 else 0) →
    ∃ (θ : Fin l → Γ((N.pullback z).dual.obj, ⊤))
      (s : Fin l → ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier Z)),
      (∀ i, ε.inv.val.app (op Z) (g.val.app (op Z) (y (.inr i))) =
        stackFiniteLocallyFree_toEtaleSection D (op Z) (s i)) ∧
      (∀ i, ((D.pullbackIso z).hom.app (op (Over.mk (𝟙 z)))).hom ((s i).1 pt) =
        Scheme.Hom.pullbackSections (𝟙 z.base) (N.pullback z).dual.obj ⊤ (θ i)) ∧
      ∀ i h,
        let t := ((Scheme.Modules.pullbackId z.base).hom.app (N.pullback z).obj).app ⊤
            ((N.pullbackIso z).hom.app (op (Over.mk (𝟙 z))) (c h))
        (verticalEvaluation (N.pullback z) t).app ⊤ (θ i) =
                if i = h then (1 : Γ(z.base, ⊤)) else 0 := by
  intro U R ε a j eu heu d q hd pair Z z pt D n l c y ub hub hp
  choose s hs using fun i : Fin l =>
    (stackFiniteLocallyFree_toEtaleSection_bijective D (op Z)).surjective
      (ε.inv.val.app (op Z) (g.val.app (op Z) (y (.inr i))))
  let θ := fun i => ((Scheme.Modules.pullbackId z.base).hom.app (N.pullback z).dual.obj).app ⊤
    ((D.pullbackIso z).hom.app (op (Over.mk (𝟙 z))) ((s i).1 pt))
  refine ⟨θ,s,fun i => (hs i).symm,?_,?_⟩
  · intro i
    let e := (SheafOfModules.evaluation z.base.ringCatSheaf (op ⊤)).mapIso
      ((Scheme.Modules.pullbackId z.base).app (N.pullback z).dual.obj)
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    exact (Scheme.Hom.pullbackSections_id _ _ (θ i)).symm
  intro i h t
  obtain ⟨u,hu,hu'⟩ := coneSpecialization_rightSection hX W U A j (c h) (ub (.inr h)) (hub h)
  obtain ⟨v,hv,hv'⟩ := heu Z u
  have hv₀ : v.1 pt = c h := (eq_of_heq (hv' pt)).symm.trans hu
  have hpair := pair Z (stackFiniteLocallyFree_toEtaleSection U (op Z) u) (y (.inr i))
  rw [hv,← hs i,hd.2] at hpair
  have eq : ((toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor)).app
      (op Z)).hom (q Z (s i) v) = if Sum.inr h = (Sum.inr i : Fin n ⊕ Fin l) then 1 else 0 := by
    rw [← hpair,← hp]
    exact congrArg (fun x => evaluateSheafDualSection (structureSheafCommRing X.toSchPseudofunctor)
      Y Z (y (.inr i)) (a.hom.val.app (op Z) x)) hu'
  rw [coneSpecialization_rightEvaluation]
  have hcomp := hd.1 Z (s i) v pt
  dsimp only at hcomp
  rw [hv₀] at hcomp
  exact hcomp.symm.trans (coneSpecialization_rightScalar W (n := n) i h _ eq)

end HodgeAtoms.Stack
