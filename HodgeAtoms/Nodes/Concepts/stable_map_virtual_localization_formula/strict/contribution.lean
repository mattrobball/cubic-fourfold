module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_descent
import HodgeAtoms.Nodes.Concepts.coherent_fixed_component_contribution.api

/-!
# Coherent contributions from the restricted descent

When the equivariant inclusion of a fixed component has coherent cells, the descent of the obstruction
complex restricts to the component. So a coherent contribution exists as soon as the absolute term
exists for the restricted descent.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T(" k "," r ")" => TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin r))
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- A coherent contribution exists if the inclusion has coherent cells and, for every restricted
descent with the prescribed isomorphism, the absolute term exists. -/
theorem exists_coherentContribution_of_term {k : Type} [Field k] (r : ℕ)
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (X : FppfSliceStack (Spec (CommRingCat.of k)))
    (hX : IsDeligneMumford (OnBase X).X)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of k))))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (T(k,r))) X.val)
    (actStrict : StrictSliceGroupAction (T(k,r)) X.val)
    (act : DmStackGroupAction (G := (T(k,r)).X) (OnBase X).X (OnBase X).toBase)
    (hTX : IsDeligneMumford (groupSchemeActionProduct (T(k,r)).X (OnBase X)).X)
    (hTTX : IsDeligneMumford (tripDom (G := (T(k,r)).X) (OnBase X).toBase))
    (α : (trivialCoherentAction (yonedaGrp.obj (T(k,r))) F.val).action ⟶ A.action)
    (P : RelativeDmCotangentPresentation (OnBase X).toBase)
    {K : DerivedCategory (DifferentialStackModules (OnBase X).X)} (φ : K ⟶ P.cotangentObject hX hS)
    (L : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (T(k,r)).X hX act K hTX
      (smallEtaleHasDerivedCategory _) hTTX (smallEtaleHasDerivedCategory _))
    (X' : AffineEquivariantDMStack k r)
    (θ : Cell((groupSchemeActionProduct (T(k,r)).X (OnBase X)).X, (OnBase X).X;
      (coherentActionMorphism A).left, act.smul))
    (hθ : IsStrictCoherentActionComparison A actStrict act.smul θ)
    (C : HasChangeGroupCells (G := G(k,r)) (splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom.hom.hom
      (coherentActionUnderlyingMap (T(k,r)) F
        (trivialCoherentAction (yonedaGrp.obj (T(k,r))) F.val) X A α) act
      (coherentFixingCell (T(k,r)) F X A α) θ)
    (H : ∀ desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (G(k,r)).X hF.1
        (trivialDmStackGroupAction (G(k,r)) F)
        ((dmStackDerivedPullback (coherentActionUnderlyingMap (T(k,r)) F
          (trivialCoherentAction (yonedaGrp.obj (T(k,r))) F.val) X A α).left hX hF.1).obj K)
        (groupSchemeActionProduct_isDeligneMumford (G(k,r)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford (G(k,r)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _),
      IsChangeGroupDescent (G := G(k,r)) (splitTorusOverSpecIso k (ULift.{0} (Fin r))).hom.hom.hom F X
        (coherentActionUnderlyingMap (T(k,r)) F
          (trivialCoherentAction (yonedaGrp.obj (T(k,r))) F.val) X A α) act
        (coherentFixingCell (T(k,r)) F X A α) θ hX hF.1 hTX
        (groupSchemeActionProduct_isDeligneMumford (G(k,r)) (OnBase F) hF.1) K
        L.descentIso desc.descentIso →
      ∃ x, AbsoluteRestrictedVirtualLocalizationTerm r F hF hX hS
        (coherentActionUnderlyingMap (T(k,r)) F
          (trivialCoherentAction (yonedaGrp.obj (T(k,r))) F.val) X A α) P φ desc X' x) :
    ∃ x, CoherentFixedComponentContribution r F hF X rfl hX hS A actStrict act hTX α P φ
      L.descentIso X' x := by
  obtain ⟨desc, hd⟩ := C.exists_descent hX hF.1 hTX
    (groupSchemeActionProduct_isDeligneMumford (G(k,r)) (OnBase F) hF.1) K hTTX
    (groupSchemeActionTriple_isDeligneMumford (G(k,r)) (OnBase F) hF.1) L
  obtain ⟨x, hx⟩ := H desc hd
  refine ⟨x, (CoherentFixedComponentContribution_def r F hF X hX hS A actStrict act hTX α P φ X'
    x).mpr ⟨θ, hθ, desc, ((isChangeGroupDescent_iff ..).mp hd).trans ?_, hx⟩⟩
  refine congrArg (fun z => fixedObstructionDescentIso _ _ _ _ _ _ _ z hX hF.1 hTX
    (groupSchemeActionProduct_isDeligneMumford (G(k,r)) (OnBase F) hF.1) K L.descentIso) ?_
  refine congrArg (fun z => _ ≪≫ z) ?_
  exact (Iso.trans_assoc _ _ _).trans (congrArg (fun z => _ ≪≫ z) (Iso.trans_assoc _ _ _))

end HodgeAtoms
