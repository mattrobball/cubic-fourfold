module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace Opposite
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Compute the transpose of the structure map on a Zariski open. -/
@[blueprint "etale_zariski_structure_map_on_opens"]
theorem etaleZariskiStructureMapOnOpens (X : Scheme.{u}) (U : X.Opens) (x : Γ(X, U)) :
    let Y := (schemeStack X).toSchPseudofunctor
    let ε := etaleZariskiRingedToposMorphism X
    let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let ρ := (RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv _ _
      ε.structureMap
    let chart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X chart.v chart.isEtale
    ρ.hom.app (op (e.functor.obj U)) (ULift.up x) =
      (toSheafify (etaleTopology Y) (structurePresheaf Y)).app (op (G.obj U))
        ((representedGlobalSectionsEvaluation U.toScheme).symm
          (X.restrictFunctorΓ.inv.app (op U) x)) := by
  intro Y ε e ρ chart G
  let J₀ := Opens.grothendieckTopology X
  let J := e.inverse.inducedTopology J₀
  let K := etaleTopology Y
  let F := e.inverse ⋙ G
  let : G.IsContinuous J₀ K :=
    openRestriction_isContinuous Y X G
      (NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl))
  let : F.IsContinuous J K := Functor.isContinuous_comp e.inverse G J J₀ K
  let : RepresentablyFlat F := etaleZariskiOpenInclusion_flat X
  let g : GeometricMorphism J K :=
    { L := F.sheafPullback (Type (u + 1)) J K
      R := F.sheafPushforwardContinuous _ J K
      adj := F.sheafAdjunctionContinuous _ J K
      preservesFiniteLimits := Functor.sheafPullbackConstruction.preservesFiniteLimits F _ J K }
  let A := (zariskiLiftedCommRingSheaf.{u,u + 1} X).1
  let B := structureSheafCommRing Y
  let adj := RingedToposMorphism.ringedInverseDirectAdjunction g
  have evaluate (m : A ⟶ (ringedDirectImage g).obj B) :
      ((adj.homEquiv A B ((adj.homEquiv A B).symm m)).hom.app
        (op (e.functor.obj U))) (ULift.up x) =
        m.hom.app (op (e.functor.obj U)) (ULift.up x) :=
    congrArg (fun n : A ⟶ (ringedDirectImage g).obj B =>
      n.hom.app (op (e.functor.obj U)) (ULift.up x)) (Equiv.apply_symm_apply _ _)
  refine (evaluate _).trans ?_
  have h := (ringedDirectImage_precomposition F g rfl).choose_spec B
  let z := (toSheafify K (structurePresheaf Y)).app (op (G.obj U))
    ((representedGlobalSectionsEvaluation U.toScheme).symm (X.restrictFunctorΓ.inv.app (op U) x))
  exact ConcreteCategory.congr_hom (CC := fun A => A)
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h) (op (e.functor.obj U))) z

end HodgeAtoms.SchemeEtaleZariski

