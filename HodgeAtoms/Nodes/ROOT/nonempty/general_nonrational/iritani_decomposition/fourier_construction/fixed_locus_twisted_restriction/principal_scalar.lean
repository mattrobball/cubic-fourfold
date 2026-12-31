module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.open_scalar
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_differential_nat_on_classes
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_subterminal_square
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_ring
import StacksFrontier.AlgebraicGeometry.Picard.SymmetricPower.ChartMap
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "IdAt" Y:arg =>
  let F := (schemeStack Y).toSchPseudofunctor
  (⟨AlgSpace.ofScheme.obj Y, 𝟙 F,
    isRepresentableWith_strongTrans_id (U := Y) (P := @Etale) (fun _ => inferInstance)⟩ :
    AlgebraicSpaceEtaleObject F)

seal inducedEtaleRingedToposMorphism in
/-- Pulling an ambient function through the full open at the identity chart
gives the ordinary pullback function there. -/
theorem bigJFixed_scalar_base {P U : Scheme.{0}} (i : U ⟶ P) (x : Γ(P, ⊤)) :
    let V := IdAt U
    let F := (schemeStack U).toSchPseudofunctor
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
    let B := (g.geometric.L.obj ((presheafToSheaf
      (etaleTopology (schemeStack P).toSchPseudofunctor) (Type 1)).obj
      (yoneda.obj (OpenAt P ⊤)))).obj.obj (op V)
    let z := ((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
      (op (AsSmall.equiv.functor.obj (⊤ : P.Opens)))).hom (ULift.up x)
    Nonempty B ∧ ∀ b : B, cotangentPulledBackRingSections g.geometric g.structureMap b z =
      (toSheafify (etaleTopology F) (structurePresheaf F)).app (op V)
        ((representedGlobalSectionsEvaluation U).symm (i.appTop x)) := by
  intro V F g B z
  obtain ⟨p, hp⟩ := exists_chartPullbackPoint i ⊤
  let l := (bigJFixed_open_terminal U).some.from V
  let m := (bigJFixed_unit_terminal U).some.from (OpenAt U ⊤)
  let q : B := (g.geometric.L.obj ((presheafToSheaf
      (etaleTopology (schemeStack P).toSchPseudofunctor) (Type 1)).obj
      (yoneda.obj (OpenAt P ⊤)))).obj.map l.op p
  refine ⟨⟨q⟩, fun b => ?_⟩
  rw [(bigJFixed_open_unique i V).allEq b q]
  let O := structureSheafCommRing F
  have hl := (bigJFixed_unit_terminal U).some.hom_ext (l ≫ m) (𝟙 V)
  let s := (toSheafify (etaleTopology F) (structurePresheaf F)).app (op V)
    ((representedGlobalSectionsEvaluation U).symm (i.appTop x))
  refine (cotangentPulledBackRingSections_restrict_point g.geometric g.structureMap l p z).symm.trans ?_
  refine (congrArg (O.obj.map l.op) ((chartPullbackPoint_ring i ⊤ p hp x).trans
    (bigJFixed_open_scalar U (i.appTop x) m).symm)).trans ?_
  change (O.obj.map m.op ≫ O.obj.map l.op) s = s
  rw [← O.obj.map_comp, ← op_comp, hl, op_id, O.obj.map_id]
  rfl

seal inducedEtaleRingedToposMorphism in
/-- On the identity chart of an affine scheme the scalar in the
principal frame comparison is the ring-theoretic image of the coefficient. -/
theorem bigJFixed_principal_scalar {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) (u : R) :
    let P := Spec (.of R)
    let U := Spec (.of S)
    let i := Spec.map (CommRingCat.ofHom φ)
    let V := IdAt U
    let F := (schemeStack U).toSchPseudofunctor
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U))
    ∀ b : (g.geometric.L.obj ((presheafToSheaf
      (etaleTopology (schemeStack P).toSchPseudofunctor) (Type 1)).obj
      (yoneda.obj (OpenAt P ⊤)))).obj.obj (op V),
    g.structureMap.hom.app (op V) (cotangentPulledBackRingSections g.geometric (𝟙 _) b
      (((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
        (op (AsSmall.equiv.functor.obj (⊤ : P.Opens)))).hom
        (ULift.up ((Scheme.ΓSpecIso (.of R)).inv u)))) =
      (toSheafify (etaleTopology F) (structurePresheaf F)).app (op V)
        ((representedGlobalSectionsEvaluation U).symm ((Scheme.ΓSpecIso (.of S)).inv (φ u))) := by
  intro P U i V F g b
  let A := structureSheafCommRing (schemeStack P).toSchPseudofunctor
  let z := ((Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
    (op (AsSmall.equiv.functor.obj (⊤ : P.Opens)))).hom
      (ULift.up ((Scheme.ΓSpecIso (.of R)).inv u))
  have h := cotangentPulledBackRingSections_square g.geometric (𝟙 A) g.structureMap
    (𝟙 _) g.structureMap (by rw [(Sheaf.ringedInverseImage g.geometric).map_id]) b
  refine (DFunLike.congr_fun h z).trans ?_
  refine ((bigJFixed_scalar_base i ((Scheme.ΓSpecIso (.of R)).inv u)).2 b).trans ?_
  exact congrArg (fun y => (toSheafify (etaleTopology F) (structurePresheaf F)).app (op V)
    ((representedGlobalSectionsEvaluation U).symm y))
    (Stacks.Hilbert.Chart.SpecMap_appTop_apply (CommRingCat.ofHom φ) u)
end HodgeAtoms
