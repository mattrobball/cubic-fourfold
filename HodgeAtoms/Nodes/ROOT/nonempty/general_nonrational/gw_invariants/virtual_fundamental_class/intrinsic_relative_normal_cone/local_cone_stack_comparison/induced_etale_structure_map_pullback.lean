module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms

open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A pulled back global function on an open comes from the inverse image ring. -/
@[blueprint "induced_etale_structure_map_pullback"]
theorem inducedEtaleStructureMapPullback {X A : Scheme.{u}} (s : X ⟶ A)
    (U : X.Opens) (a : Γ(A, ⊤)) :
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hA := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A)
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap s) hA hX
    let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X chart.v chart.isEtale
    let Y := (schemeStack X).toSchPseudofunctor
    ∃ t, φ.structureMap.hom.app (op (G.obj U)) t =
      (toSheafify (etaleTopology Y) (structurePresheaf Y)).app (op (G.obj U))
        ((representedGlobalSectionsEvaluation U.toScheme).symm ((U.ι ≫ s).appTop a)) := by
  intro hX hA φ chart G Y
  let W := G.obj U
  let V := ((schemeEtaleComparisonFunctor A).obj (Scheme.Etale.mk (𝟙 A))).object
  let g := schemeStackMap s
  let Z := (schemeStack A).toSchPseudofunctor
  let F := sectionPairFunctor g hA hX
  have sq : Iso (C := (schemeStack U.toScheme).toSchPseudofunctor ⟶
      (schemeStack A).toSchPseudofunctor)
      ((Pseudofunctor.ofPresheafMap (yoneda.map (U.ι ≫ s))).vcomp V.v)
      (W.v.vcomp (schemeStackMap s)) := by
    have hsub : ∀ (C : Scheme.{u}ᵒᵖ) (M N : (schemeStack A).toSchPseudofunctor.obj ⟨C⟩),
        Subsingleton (M ⟶ N) := fun _ M N =>
      inferInstanceAs
        (Subsingleton ((show ULift (Discrete _) from M).down ⟶
          (show ULift (Discrete _) from N).down))
    rw [schemeStackMap_def]
    exact Pseudofunctor.StrongTrans.isoMk
      (fun T => by
        rcases T with ⟨⟨S⟩⟩
        exact Cat.Hom.isoMk (NatIso.ofComponents
          (fun x : ULift.{u + 1} (Discrete (S ⟶ U.toScheme)) =>
            eqToIso (congrArg ULift.up (congrArg Discrete.mk (by
              show (x.down.as ≫ U.ι ≫ s) ≫ 𝟙 A = ((x.down.as ≫ U.ι) ≫ 𝟙 X) ≫ s
              simp only [Category.comp_id, Category.assoc]))))
          (fun _ => (hsub _ _ _).elim _ _)))
      (fun _ => by apply Cat.Hom₂.ext; ext _; exact (hsub _ _ _).elim _ _)
  let q : (F.obj V).obj.obj (op W) :=
    ⟨ObjectProperty.homMk (yoneda.map (U.ι ≫ s)), sq⟩
  let S := structureSheafCommRing Z
  let T := structureSheafCommRing Y
  let adj := Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric
  let z := (representedGlobalSectionsEvaluation A).symm a
  let u := (toSheafify (etaleTopology Z) (structurePresheaf Z)).app (op V) z
  let w : F.obj V ⟶ (sheafCompose (etaleTopology Y) (forget CommRingCat.{u + 1})).obj
      ((Sheaf.ringedInverseImage φ.geometric).obj S) := (adj.unit.app S).hom.app (op V) u
  refine ⟨w.hom.app (op W) q, ?_⟩
  let β := structureSheafRingMap g hA hX
  have h := (adj.homEquiv_unit S T ((adj.homEquiv S T).symm β)).symm.trans
    (Equiv.apply_symm_apply _ _)
  have hv := congrArg (fun m : S ⟶ (Sheaf.ringedDirectImage φ.geometric).obj T =>
    m.hom.app (op V) u) h
  refine (congrArg (fun m : F.obj V ⟶
    (sheafCompose (etaleTopology Y) (forget CommRingCat.{u + 1})).obj T =>
    m.hom.app (op W) q) hv).trans ?_
  let A' := structurePresheaf Z
  let T' := (Sheaf.ringedDirectImage φ.geometric).obj T
  let sh := sheafificationAdjunction (etaleTopology Z) CommRingCat.{u + 1}
  have eval (m : A' ⟶ T'.obj) :
      (((sh.homEquiv A' T').symm m).hom.app (op V)) u = m.app (op V) z :=
    congrArg (fun n : A' ⟶ T'.obj => n.app (op V) z) (Equiv.apply_symm_apply (sh.homEquiv A' T') m)
  refine (congrArg (fun m : F.obj V ⟶
    (sheafCompose (etaleTopology Y) (forget CommRingCat.{u + 1})).obj T =>
    m.hom.app (op W) q) (eval _)).trans ?_
  have tr : globalFunctionsMap (yoneda.map (U.ι ≫ s)) z =
      (representedGlobalSectionsEvaluation U.toScheme).symm ((U.ι ≫ s).appTop a) := by
    apply Subtype.ext
    funext j
    rw [globalFunctionsMap_apply_val]
    exact ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop j.val (U.ι ≫ s)) a
  exact congrArg ((toSheafify (etaleTopology Y) (structurePresheaf Y)).app (op W)) tr

end HodgeAtoms.Stack

