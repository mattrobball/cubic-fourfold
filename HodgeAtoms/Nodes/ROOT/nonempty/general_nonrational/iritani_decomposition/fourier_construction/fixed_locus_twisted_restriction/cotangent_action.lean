module
public import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.differentials.api
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.def.chow.virtual_localization.fixed_cone_in_moving_bundle.degree_zero_cell.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.fixed_cone_in_moving_bundle.degree_zero_composition.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_naturality.api
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.module_unit_face
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory

set_option cleanup.letToHave false in
/-- The action of a target endomorphism on the restricted cotangent
complex induces its ordinary differential on degree zero homology. -/
theorem bigJFixed_cotangent_action {S : Scheme.{0}} (X : StackOver S) {F : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X.X) (hF : IsDeligneMumford F)
    (g : StackInGroupoids.Hom F X.X) (u : StackInGroupoids.Hom X.X X.X)
    (AX : RelativeDmCotangentPresentation X.toBase) (ha : g = g.vcomp u) :
    let hS := schemeStack_isDeligneMumford S
    let b := Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor
    let P := dmStackDerivedPullback g hX hF
    let C := dmModulePullback g hX hF
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules F) 0
    let Ω := dmBaseDifferentials hX X.toBase
    let eps := DerivedCategory.singleFunctorCompHomologyFunctorIso (DifferentialStackModules F) 0
    let W := H.map (P.map (dmCotangentToDifferentials (X := X) hX AX) ≫
      dmDegreeZeroPullback g hX hF Ω) ≫ eps.hom.app _
    ∀ (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := X.X.toSchPseudofunctor)
        (G := (schemeStack S).toSchPseudofunctor)) (u.vcomp X.toBase) (X.toBase.vcomp b))
      (D : (dmModulePullback u hX hX).obj Ω ≅ Ω),
    DmRelativeDifferentialOnSections hS hX hS hX X.toBase X.toBase u D.hom →
    let δ := (RelativeDmCotangentDescent hX hX hS.isAlgebraicStack hS.isAlgebraicStack
      X.toBase X.toBase u b cell AX AX).val
    let c := @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := F.toSchPseudofunctor)
      (G := X.X.toSchPseudofunctor)) _ _ ha
    let sigma := (dmEtaleDerivedTwoMorphism hX hF c ≪≫ dmDerivedPullbackCompIso u g hX hX hF).hom.app
      (AX.cotangentObject hX hS.isAlgebraicStack) ≫ P.map δ
    H.map sigma ≫ W = W ≫ (dmModulePullbackCongr hX hF ha).hom.app Ω ≫
      (dmModulePullbackComp g u hF hX hX).inv.app Ω ≫ C.map D.hom := by
  intro hS b P C H Ω eps W cell D hD δ c sigma
  obtain ⟨d,hd,h⟩ := dmCotangentToDifferentials_square X X hX hX u b cell AX AX
  obtain ⟨_,_,hu⟩ := dmRelativeDifferentialOnSquare hS hX hS hX X.toBase X.toBase u b cell
  rw [(hu d hd).trans (hu D.hom hD).symm] at h
  let A := dmCotangentToDifferentials (X := X) hX AX
  let B := P.map A ≫ dmDegreeZeroPullback g hX hF Ω
  let L := DerivedCategory.singleFunctor (DifferentialStackModules F) 0
  let φ := (dmModulePullbackCongr hX hF ha).hom.app Ω ≫
    (dmModulePullbackComp g u hF hX hX).inv.app Ω ≫ C.map D.hom
  let τ := dmEtaleDerivedTwoMorphism hX hF c ≪≫ dmDerivedPullbackCompIso u g hX hX hF
  have hn := τ.hom.naturality A
  rw [Functor.comp_map] at hn
  have he : (etalePullbackTwoIso hX hF c).hom.app Ω = (dmModulePullbackCongr hX hF ha).hom.app Ω :=
    (RestrictedModule.etalePullbackTwoIso_eqc hX hF ha Ω).trans
      (dmModulePullbackCongr_hom_app hX hF ha Ω).symm
  have hs : sigma ≫ B = B ≫ L.map φ := by
    change (τ.hom.app _ ≫ P.map δ) ≫ P.map A ≫ _ = (_ ≫ _) ≫ _
    rw [Category.assoc, ← Category.assoc (P.map δ), ← P.map_comp, h,
      P.map_comp, P.map_comp, Category.assoc (P.map _), Category.assoc (P.map _),
      dmDegreeZeroPullback_naturality, ← Category.assoc, ← hn]
    simp only [τ, Iso.trans_hom, NatTrans.comp_app, Category.assoc]
    rw [dmDegreeZeroPullback_comp, dmDegreeZeroPullback_two, he]
  have hn' := eps.hom.naturality φ
  change H.map (L.map φ) ≫ eps.hom.app _ = eps.hom.app _ ≫ φ at hn'
  change H.map sigma ≫ H.map B ≫ eps.hom.app _ = (H.map B ≫ eps.hom.app _) ≫ φ
  rw [← Category.assoc, ← H.map_comp, hs, H.map_comp, Category.assoc, hn', Category.assoc]

end HodgeAtoms
