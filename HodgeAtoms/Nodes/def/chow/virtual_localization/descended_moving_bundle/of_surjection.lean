module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_bundle
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.bundle_exists
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_descends

/-!
# A descended conormal bundle from an equivariant surjection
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
seal HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension sliceExtensionTotalComparison

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val

/-- Let `M` be a linearized finite locally free module on `F` with an equivariant surjection to the
conormal module of `F` in `X`, which followed by the conormal differential is `h`. Then `M` and `h`
have a descended conormal bundle. -/
theorem nonempty_descendedConormalBundle {k : Type u} [Field k]
    (F : FppfSliceStack Pt[k]) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : AffineEquivariantDMStack k 1)
    (α : (Triv[(TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))), F]).action ⟶ X.action.action)
    (hi : Stack.IsClosedImmersion (trivialActionUnderlyingMap F X α).left)
    (M : DifferentialStackModules (OnBase F).X)
    (hM : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) M)
    (L : DmStackModuleLinearization Pt[k] (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X hF.1
      (trivialDmStackGroupAction (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) F)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF.1) M)
    (h : M ⟶ (dmModulePullback (trivialActionUnderlyingMap F X α).left X.isDM.1 hF.1).obj
      (dmBaseDifferentials X.isDM.1 X.toStackOver.toBase))
    (H :
      let hX := X.isDM.1
      let hGF := groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF.1
      let hGX := groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase X.stack) hX
      let hGGF := groupSchemeActionTriple_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF.1
      let A := X.action.restrictGroup (yonedaGrp.map (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom)
      let α' := restrictTrivialEquivariant (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom F X.stack X.action α
      let i : StackOver.Hom (OnBase F) (OnBase X.stack) := trivialActionUnderlyingMap F X α
      let d := dmConormalDifferential hF.1 hX (schemeStack_isDeligneMumford Pt[k]) i.left
        (OnBase X.stack).toBase
      ∃ (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.stack.val ≅
          sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
            (show F.val ⟶ X.stack.val from (Triv[(splitTorusOver Pt[k] (ULift.{u} (Fin 1))), F]).restrict ▸ A.restrict ▸
              (yonedaGrp.obj (splitTorusOver Pt[k] (ULift.{u} (Fin 1)))).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α'))
        (vertical : ∀ z, (CoGrothendieck.forget X.stack.val).IsHomLift
          (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
        (c : DmStackModuleLinearization Pt[k] (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X hF.1 (trivialDmStackGroupAction (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) F) hGF
          hGGF (dmConormalModule i.left hX hF.1))
        (l : DmStackModuleLinearization Pt[k] (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X hF.1 (trivialDmStackGroupAction (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) F) hGF
          hGGF ((dmModulePullback i.left hX hF.1).obj
            (dmBaseDifferentials hX (OnBase X.stack).toBase)))
        (q : M ⟶ dmConormalModule i.left hX hF.1),
        IsCoherentFixedConormal A α' i e vertical hF.1 hX hGF hGX hGGF ⟨_, _, d, c, l⟩ ∧ Epi q ∧
          IsEquivariantModuleHom 1 F hF.1 L c q ∧ q ≫ d = h) :
    Nonempty (DescendedConormalBundle F hF X α M L.lin h) := by
  exact H.elim fun e he => he.elim fun v hv => hv.elim fun c hc => hc.elim fun l hl =>
    hl.elim fun q hq =>
    (exists_descendedBundle_of_linearization F hF M hM L).elim fun N hN =>
    hN.elim fun ε hε =>
    (exists_descendedConormalSurjection F hF X α hi e v c l hq.1 M L q hq.2.1 hq.2.2.1 N ε hε).elim fun Q hQ =>
    ⟨⟨N, ε, hε, Q, hq.2.2.2 ▸ hQ⟩⟩

end HodgeAtoms
