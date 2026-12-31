module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_bundle
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group

import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_descends_linearization
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.quotient_atlas_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.quotientClosedImmersion
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth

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
seal HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension sliceExtensionTotalComparison

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val

/-- Let the split torus act trivially on `F` and let `α` be an equivariant closed immersion into `X`.
An equivariant surjection from the pullback of the dual of `N` to the conormal module of `F` in `X`
descends to a surjection from the dual of `N` to the conormal sheaf of the map of quotient stacks. -/
theorem exists_descendedConormalSurjection {k : Type u} [Field k]
    (F : FppfSliceStack Pt[k]) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : AffineEquivariantDMStack k 1) (α : (Triv[(TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))), F]).action ⟶ X.action.action)
    (hi : Stack.IsClosedImmersion (trivialActionUnderlyingMap F X α).left) :
    let hX := X.isDM.1
    let hGF := groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF.1
    let hGX := groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase X.stack) hX
    let hGGF := groupSchemeActionTriple_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF.1
    let A := X.action.restrictGroup (yonedaGrp.map (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom)
    let α' := restrictTrivialEquivariant (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom F X.stack X.action α
    let i : StackOver.Hom (OnBase F) (OnBase X.stack) := trivialActionUnderlyingMap F X α
    let d := dmConormalDifferential hF.1 hX (schemeStack_isDeligneMumford Pt[k]) i.left
      (OnBase X.stack).toBase
    ∀ (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.stack.val ≅
        sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
          (show F.val ⟶ X.stack.val from (Triv[(splitTorusOver Pt[k] (ULift.{u} (Fin 1))), F]).restrict ▸ A.restrict ▸
            (yonedaGrp.obj (splitTorusOver Pt[k] (ULift.{u} (Fin 1)))).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α'))
      (vertical : ∀ z, (CoGrothendieck.forget X.stack.val).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
      (c : DmStackModuleLinearization Pt[k] (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X hF.1 (trivialDmStackGroupAction (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) F) hGF
        hGGF (dmConormalModule i.left hX hF.1))
      (l : DmStackModuleLinearization Pt[k] (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X hF.1 (trivialDmStackGroupAction (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) F) hGF
        hGGF ((dmModulePullback i.left hX hF.1).obj (dmBaseDifferentials hX (OnBase X.stack).toBase)))
      (_ : IsCoherentFixedConormal A α' i e vertical hF.1 hX hGF hGX hGGF ⟨_, _, d, c, l⟩)
      (M : DifferentialStackModules (OnBase F).X)
      (L : DmStackModuleLinearization Pt[k] (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X hF.1 (trivialDmStackGroupAction (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) F) hGF
        hGGF M)
      (q : M ⟶ dmConormalModule i.left hX hF.1) (_ : Epi q)
      (_ : IsEquivariantModuleHom 1 F hF.1 L c q)
      (N : StackFiniteLocallyFreeModule (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F Triv[(TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))), F]).X)
      (ε : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
          (stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F Triv[(TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))), F]).left
          (stackFiniteLocallyFree_dual N))) ≅ M)
      (_ : IsLabelledQuotientModuleLinearization (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (splitTorusOverSpecIso k (ULift.{u} (Fin 1))) hF.1 hGF
        (stackFiniteLocallyFree_dual N) M ε L.lin),
      ∃ Q : StackConormalSurjection
          (stackActionQuotientMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F X.stack Triv[(TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))), F] X.action α).left N,
        ConormalSurjectionLiesOver (i := i.left) (hF := hF.1) (hX := hX)
          (stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F Triv[(TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))), F]).left
          (stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) X.stack X.action).left
          Q X.toStackOver.toBase ε (q ≫ d) := by
  intro hX hGF hGX hGGF A α' i d e vertical c l hc M L q hq hqe N ε hN
  have hd : SmoothOfRelativeDimension 1
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))).X.hom :=
    splitTorusGroup_smoothOfRelativeDimension (k := k) 1
  have hG : Smooth (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))).X.hom :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hd).1
  exact exists_descendedConormalSurjection_of_linearization
    (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F X.stack
    (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (splitTorusOverSpecIso k (ULift.{u} (Fin 1))) X.action α i
    rfl hF.1 hX hGF hGX hGGF
    (isClosedImmersion_equivariantQuotientMap (F := trivialEquivariantDMStack F hF 1) (X := X) α hi)
    (exists_smooth_lift_quotientAtlas X.stack X.action) e vertical c l hc M L.lin q hq
    ((isEquivariantModuleHom_iff 1 F hF.1 L c q).1 hqe) N ε hN

end HodgeAtoms
