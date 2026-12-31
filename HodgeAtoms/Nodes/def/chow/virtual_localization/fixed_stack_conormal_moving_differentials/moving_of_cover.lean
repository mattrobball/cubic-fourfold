module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_differential
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.module_moving_subsheaf_exists_iso.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.complement_image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.weight_zero.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.equivariant
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.lin_iso_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.equivariant_factor

public noncomputable section

open TauCeti.AlgebraicGeometry.Spaces
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "BaseAct(" G "," F ")" => trivialCoherentAction (yonedaGrp.obj G) (F).val

/-- The local kernel criterion for the weight-zero projectors gives the
equivariant moving-summand description of the conormal differential. -/
theorem coherentFixedConormal_moving_of_etaleCover (r : ℕ)
    {S : Scheme.{u}} {F X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (splitTorusOver S (ULift (Fin r)))) X.val)
    (α : (BaseAct(splitTorusOver S (ULift (Fin r)),F)).action ⟶ A.action)
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
      sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
        (show F.val ⟶ X.val from
          (BaseAct(splitTorusOver S (ULift (Fin r)),F)).restrict ▸ A.restrict ▸
            (yonedaGrp.obj (splitTorusOver S (ULift (Fin r)))).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
    (hi : Stack.IsClosedImmersion i.left)
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift (Fin r))).X (OnBase F)).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift (Fin r))).X (OnBase X)).X)
    (hGGF : IsDeligneMumford (tripDom (G := (splitTorusOver S (ULift (Fin r))).X) (OnBase F).toBase)) :
    let D := coherentFixedConormalDifferential A α i e vertical hi hF hX hGF hGX hGGF
    let G := splitTorusOver S (ULift (Fin r))
    let R := ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)
    ∀ (qcC : SheafOfModules.isQuasicoherent R D.conormal)
      (qcM : SheafOfModules.isQuasicoherent R D.differentials),
    let q := moduleWeightProjector r F hF D.conormal qcC D.conormalLinearization 1
    let p := moduleWeightProjector r F hF D.differentials qcM D.differentialsLinearization 1
    let N := moduleMovingSubsheaf r F hF D.differentials qcM D.differentialsLinearization
    let j := moduleMovingSubsheafInclusion r F hF D.differentials qcM D.differentialsLinearization
    (∀ U : AffineEtaleChart (OnBase F).X,
      ∃ (I : Type u) (W : I → AlgebraicSpaceEtaleObject (OnBase F).X.toSchPseudofunctor)
        (g : ∀ k : I, W k ⟶ U.object),
        Presieve.ofArrows W g ∈ etalePrecoverage (OnBase F).X.toSchPseudofunctor U.object ∧
        (∀ k : I, ∀ s : D.conormal.val.obj (op (W k)), q.val.app (op (W k)) s = 0) ∧
        (∀ k : I, Function.Injective (D.differential.val.app (op (W k)))) ∧
        (∀ k : I, ∀ t : D.differentials.val.obj (op (W k)), p.val.app (op (W k)) t = 0 →
          ∃ s : D.conormal.val.obj (op (W k)), D.differential.val.app (op (W k)) s = t)) →
    IsEquivariantModuleHom r F hF D.conormalLinearization D.differentialsLinearization D.differential ∧
    Limits.IsZero (moduleWeightSubsheaf r F hF D.conormal qcC D.conormalLinearization 1) ∧
    Mono D.differential ∧
    ∃ (iso : D.conormal ≅ N)
      (lin : DmStackModuleLinearization S G.X hF (trivialDmStackGroupAction G F) hGF hGGF N),
      iso.hom ≫ j = D.differential ∧
      IsEquivariantModuleHom r F hF D.conormalLinearization lin iso.hom ∧
      IsEquivariantModuleHom r F hF lin D.differentialsLinearization j := by
  intro D G R qcC qcM q p N j hCover
  have hd := coherentFixedConormalDifferential_isEquivariant r A α i e vertical hi hF hX hGF hGX hGGF
  have hComm : D.differential ≫ p = q ≫ D.differential :=
    (splitTorus_moduleWeightProjectors r F hF).2.2.1 qcC qcM
      D.conormalLinearization D.differentialsLinearization D.differential hd 1
  have hp : p ≫ p = p := (splitTorus_moduleWeightProjectors r F hF).1
    D.differentials qcM D.differentialsLinearization 1
  obtain ⟨hq, hmono, b, hb⟩ :=
    complementImage_of_etaleCover hF D.differential q p hComm hp hCover
  refine ⟨hd, moduleWeightSubsheaf_isZero_of_projector_eq_zero r F hF D.conormal qcC
    D.conormalLinearization 1 hq, hmono, ?_⟩
  obtain ⟨a, ha⟩ := moduleMovingSubsheaf_exists_iso_image r F hF D.differentials qcM
    D.differentialsLinearization
  let iso : D.conormal ≅ N := b ≪≫ a.symm
  have hfac : iso.hom ≫ j = D.differential := by
    change (b.hom ≫ a.inv) ≫ moduleMovingSubsheafInclusion r F hF D.differentials qcM
      D.differentialsLinearization = _
    rw [← ha, Category.assoc, Iso.inv_hom_id_assoc]
    exact hb
  refine (coherentFixedConormal_linearization_of_iso
    A α i e vertical hi hF hX hGF hGX hGGF iso).elim fun lin hlin => ?_
  refine ⟨iso, lin, hfac, (isEquivariantModuleHom_iff r F hF _ _ _).mpr hlin, ?_⟩
  apply (isEquivariantModuleHom_iff r F hF _ _ _).mpr
  let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)) hF hGF
  let Q := dmModulePullback (trivialDmStackGroupAction G F).smul hF hGF
  exact naturality_of_epi_factor P Q D.conormalLinearization.lin.hom lin.lin.hom
    D.differentialsLinearization.lin.hom iso.hom j D.differential hfac hlin
    ((isEquivariantModuleHom_iff r F hF _ _ _).mp hd)

end HodgeAtoms
