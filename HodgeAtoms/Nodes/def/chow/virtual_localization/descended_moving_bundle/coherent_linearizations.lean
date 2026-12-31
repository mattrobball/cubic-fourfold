module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_differential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.moving_linearization
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.conormal_data_eq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.equivariant

/-!
# Coherent conormal data with its moving part
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Conormal data which are given modules and a given map with some linearizations give these linearizations,
with every property of the data. -/
private theorem exists_linearizations_of_data (r : ℕ) {S : Scheme.{u}} {F : FppfSliceStack S}
    (hF : IsDeligneMumford (OnBase F).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)).X)
    (hGGF : IsDeligneMumford (tripDom (G := (splitTorusOver S (ULift.{u} (Fin r))).X) (OnBase F).toBase))
    {C Ω : DifferentialStackModules (OnBase F).X} (d : C ⟶ Ω)
    (Φ : EquivariantConormalDifferentialData hF (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) hGF hGGF → Prop)
    (D : EquivariantConormalDifferentialData hF (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) hGF hGGF)
    (hΦ : Φ D) (hE : IsEquivariantModuleHom r F hF D.conormalLinearization D.differentialsLinearization
      D.differential) (hm : D.IsMoving r)
    (hD : ∃ (c : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hF (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) hGF hGGF C)
      (l : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hF (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) hGF hGGF Ω),
      D = ⟨C, Ω, d, c, l⟩) :
    ∃ (c : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hF (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) hGF hGGF C)
      (l : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hF (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) hGF hGGF Ω),
      Φ ⟨C, Ω, d, c, l⟩ ∧ IsEquivariantModuleHom r F hF c l d ∧
        ∃ (qc : SheafOfModules.isQuasicoherent
            (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) Ω)
          (v : C ≅ moduleMovingSubsheaf r F hF Ω qc l),
          v.hom ≫ moduleMovingSubsheafInclusion r F hF Ω qc l = d := by
  obtain ⟨c, l, rfl⟩ := hD
  exact ⟨c, l, hΦ, hE, (EquivariantConormalDifferentialData.isMoving_iff r _).mp hm⟩

/-- The coherent conormal differential in the form of two linearizations, with its moving part and its
equivariance. -/
theorem exists_coherentConormal_linearizations (r : ℕ) {S : Scheme.{u}} {F X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))) X.val)
    (α : (Triv[(splitTorusOver S (ULift.{u} (Fin r))), F]).action ⟶ A.action) (i : StackOver.Hom (OnBase F) (OnBase X))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
        sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
          (show F.val ⟶ X.val from (Triv[(splitTorusOver S (ULift.{u} (Fin r))), F]).restrict ▸ A.restrict ▸
            (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
    (hi : Stack.IsClosedImmersion i.left)
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase X)).X)
    (hGGF : IsDeligneMumford (tripDom (G := (splitTorusOver S (ULift.{u} (Fin r))).X) (OnBase F).toBase))
    (hm : (coherentFixedConormalDifferential A α i e vertical hi hF hX hGF hGX hGGF).IsMoving r) :
    let d := dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i.left (OnBase X).toBase
    ∃ (c : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hF (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) hGF hGGF
        (dmConormalModule i.left hX hF))
      (l : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hF (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) hGF hGGF
        ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase))),
      IsCoherentFixedConormal A α i e vertical hF hX hGF hGX hGGF ⟨_, _, d, c, l⟩ ∧
        IsEquivariantModuleHom r F hF c l d ∧
        ∃ (qc : SheafOfModules.isQuasicoherent
            (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))
            ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase)))
          (v : dmConormalModule i.left hX hF ≅ moduleMovingSubsheaf r F hF _ qc l),
          v.hom ≫ moduleMovingSubsheafInclusion r F hF _ qc l = d := by
  exact exists_linearizations_of_data r hF hGF hGGF _
    (fun D => IsCoherentFixedConormal A α i e vertical hF hX hGF hGX hGGF D) _
    (coherentFixedConormalDifferential_spec A α i e vertical hi hF hX hGF hGX hGGF)
    (coherentFixedConormalDifferential_isEquivariant r A α i e vertical hi hF hX hGF hGX hGGF) hm
    ((isCoherentFixedConormal_exists_eq A α i e vertical hF hX hGF hGX hGGF _
      (coherentFixedConormalDifferential_spec A α i e vertical hi hF hX hGF hGX hGGF)).imp
        fun _ h => h.imp fun _ h => h.1)

end HodgeAtoms
