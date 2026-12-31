module

import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.closed_end
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.cotangent
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_point.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry MonoidalCategory
namespace HodgeAtoms
attribute [local instance] CategoryTheory.uliftCategory smallEtaleHasDerivedCategory

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
set_option backward.isDefEq.respectTransparency false in
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism Sheaf.moduleDirectImage in
/-- A generating conormal section gives an étale frame with the prescribed
kernel section value at any test object. -/
theorem bigJFixed_conormal_generator {U P : Scheme.{0}} (i : U ⟶ P)
    [AlgebraicGeometry.IsClosedImmersion i] (x : Γ(i.ker.sheaf, ⊤))
    (hx : IsIso (((Scheme.Modules.pullback i).obj i.ker.sheaf).unitHomEquivTop.symm
      (i.pullbackSections i.ker.sheaf ⊤ x)))
    (ht : IsTerminal (OpenAt U ⊤))
    (V : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let A := (structureSheafCommRing (schemeStack U).toSchPseudofunctor).obj.obj (op V)
    let B := (g.geometric.L.obj ((presheafToSheaf
      (etaleTopology (schemeStack P).toSchPseudofunctor) (Type 1)).obj
        (yoneda.obj (OpenAt P ⊤)))).obj.obj (op V)
    ∃ (p : B) (e : 𝟙_ (DifferentialStackModules (schemeStack U)) ≅ comparisonIdeal i)
      (s : (cotangentKernelInSourceRing.{1} g.structureMap).val.obj (op V)),
      e.hom.val.app (op V) (1 : A) = cotangentKernelSectionClass g.structureMap s ∧
      cotangentKernelSectionValue g.structureMap s =
        cotangentPulledBackRingSections g.geometric (𝟙 _) p
          (((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
            (op (AsSmall.equiv.functor.obj (⊤ : P.Opens)))).hom
            (ULift.up (i.ker.sheafι.val.app (op ⊤) x))) := by
  intro hP hU g A B
  let M := comparisonIdeal i
  obtain ⟨I⟩ := nonempty_relativeDmCotangentPresentation
    (⟨schemeStack U, schemeStackMap i⟩ : StackOver P) hU
  obtain ⟨r, θ, a, _, ha⟩ := exists_chartConormalEnd_of_isClosedImmersion i I M (Iso.refl _)
  obtain ⟨rP, k, m, c, _, hE, hk, hm, hpb, _⟩ := (isChartConormalEnd_iff i I M r a).mp ha
  obtain ⟨e, he⟩ := bigJFixed_model_frame U _ _ hx M r θ ht
  let T := OpenAt U ⊤
  let IE := (normalChartEtaleModule P).obj i.ker.sheaf
  let x' := cast (etaleZariskiDirectImage_obj_eq_top P IE ⊤) (rP.hom.app (op ⊤) (ULift.up x))
  let p := (exists_chartPullbackPoint i ⊤).choose
  let l := ht.from V
  let b : B := (g.geometric.L.obj ((presheafToSheaf
    (etaleTopology (schemeStack P).toSchPseudofunctor) (Type 1)).obj
      (yoneda.obj (OpenAt P ⊤)))).obj.map l.op p
  let S := (Sheaf.ringedInverseImage g.geometric).obj
    (structureSheafCommRing (schemeStack P).toSchPseudofunctor)
  let j : Sheaf.RingedToposMorphism _ S := ⟨g.geometric, 𝟙 S⟩
  let s := k.hom.val.app (op V) (modulePullbackPointValue j IE b x')
  refine ⟨b, e ≪≫ c.symm, s, ?_, cotangentKernelValue_of_isChartCotangentKernelComparison
    i rP k hE hk ⊤ x b⟩
  have eq := chartPullbackPoint_model_canonical i i.ker.sheaf IE M rP r (m ≫ c.hom) hpb ⊤ x
  let u := e.hom ≫ c.inv
  have htop : u.val.app (op T)
      (1 : (structureSheafCommRing (schemeStack U).toSchPseudofunctor).obj.obj (op T)) =
      m.val.app (op T) (modulePullbackPointValue g IE p x') := by
    change c.inv.val.app (op T) (e.hom.val.app (op T) _) = _
    refine (congrArg (c.inv.val.app (op T)) (he.trans eq.symm)).trans ?_
    change ((m ≫ c.hom) ≫ c.inv).val.app (op T) _ = _
    rw [Category.assoc, c.hom_inv_id, Category.comp_id]
  have nat := congrArg (fun f => f.hom
    (1 : (structureSheafCommRing (schemeStack U).toSchPseudofunctor).obj.obj (op T)))
      (u.val.naturality l.op)
  rw [← cotangentKernelClass_of_isChartConormalModuleMap i k m hm b x']
  unfold b
  refine Eq.trans ?_ (congrArg (m.val.app (op V)) (modulePullbackPointValue_restrict g IE l p x').symm)
  have h1 : (SheafOfModules.unit (ringCatSheaf
      (structureSheafCommRing (schemeStack U).toSchPseudofunctor))).val.map l.op
      (1 : (structureSheafCommRing (schemeStack U).toSchPseudofunctor).obj.obj (op T)) =
        (1 : A) := map_one ((structureSheafCommRing (schemeStack U).toSchPseudofunctor).obj.map l.op).hom
  refine (congrArg (u.val.app (op V)) h1.symm).trans (nat.trans ?_)
  refine (congrArg (fun x => M.val.map l.op x) htop).trans ?_
  exact (congrArg (fun f => f.hom (modulePullbackPointValue g IE p x'))
    (m.val.naturality l.op)).symm

end HodgeAtoms
