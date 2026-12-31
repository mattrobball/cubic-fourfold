module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.differentials_compat
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.moving_linearization
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_differential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.coherent_conormal_data
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.base_differentials

/-!
# The restricted differentials of a coherent action

Let `i` be an equivariant closed immersion from a stack with trivial action. Restrict the action to a
split torus. When the conormal sheaf is the moving part of the restricted differentials for the
coherent linearization, the same holds for a linearization which corresponds to the pullbacks of
functions along the projection and the action, through the cells of the change of groups.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "BaseAct(" T "," F ")" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
local notation "Rel(" p ", " hB ", " hX ")" =>
  (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hB hX).structureMap).1

/-- Let `T` act coherently on `X`, let `F` have the trivial action and let the equivariant map `α`
be a closed immersion. Restrict everything along `ρ` from the split torus. Suppose that the
conormal sheaf is the moving part of the restricted differentials for every coherent conormal
differential of the restricted map. Then the restricted differentials have a linearization with this
moving part which corresponds to the pullbacks of functions along the projection and an action map
`aS` compared with the coherent one by `θ`. -/
theorem exists_linearization_of_coherent (r : ℕ) {S : Scheme.{u}} {T : Grp (Over S)}
    (ρ : splitTorusOver S (ULift.{u} (Fin r)) ⟶ T) (F X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (α : (BaseAct(T,F)).action ⟶ A.action)
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase X)).X)
    (hTX : IsDeligneMumford (groupSchemeActionProduct T.X (OnBase X)).X)
    (hGGF : IsDeligneMumford
      (tripDom (G := (splitTorusOver S (ULift.{u} (Fin r))).X) (OnBase F).toBase))
    {aS : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X}
    (θ : Cell((groupSchemeActionProduct T.X (OnBase X)).X, (OnBase X).X;
      (coherentActionMorphism A).left, aS)) :
    let G := splitTorusOver S (ULift.{u} (Fin r))
    let i := coherentActionUnderlyingMap T F (BaseAct(T,F)) X A α
    ∀ (hi : Stack.IsClosedImmersion i.left),
    (∀ e' vertical',
      (coherentFixedConormalDifferential (A.restrictGroup (yonedaGrp.map ρ))
        (restrictTrivialEquivariant ρ F X A α) i e' vertical' hi hF hX hGF hGX hGGF).IsMoving r) →
    ∃ L : MovingLinearization r hF hGF hGGF
        (dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i.left (OnBase X).toBase),
      RestrictsDifferentialsAlong hF hX hGF hTX i.left
        ((groupSchemeActionProductChangeGroup ρ.hom.hom (OnBase F)).vcomp
          (groupSchemeActionProductMap T.X i).left)
        (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) aS
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)) (trivialDmStackGroupAction G F).smul
        (changeGroupProjectionCell ρ.hom.hom F X i)
        (changeGroupActionCell ρ.hom.hom F X i (coherentFixingCell T F X A α) θ)
        (groupSchemeActionProductChangeGroup ρ.hom.hom (OnBase X))
        (OnBase X).toBase (actFst (G := G.X) (OnBase X).toBase) L.linearization.lin := by
  intro G i hi hmov
  obtain ⟨e', v', c', w, hbefore, hafter⟩ := exists_restrictGroup_cells ρ F X A α i
    (coherentActionUnderlyingMapComparison T F (BaseAct(T,F)) X A α)
    (coherentActionUnderlyingMapComparison_vertical T F (BaseAct(T,F)) X A α)
  have hD := coherentFixedConormalDifferential_spec (A.restrictGroup (yonedaGrp.map ρ))
    (restrictTrivialEquivariant ρ F X A α) i e' v' hi hF hX hGF hGX hGGF
  obtain ⟨L, hL⟩ := IsCoherentFixedConormal.exists_movingLinearization r _ _ i e' v' hF hX hGF hGX
    hGGF _ hD (hmov e' v')
  obtain ⟨cart, H⟩ := IsCoherentFixedConormal.restrictsDifferentials r _ _ i e' v' hF hX hGF hGX
    hGGF _ hD
  refine ⟨L, ?_⟩
  exact RestrictsDifferentials.along hF hX hGF hTX hGX i.left _ (groupSchemeActionProductMap G.X i).left
    (groupSchemeActionProductChangeGroup ρ.hom.hom (OnBase X))
    (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) aS _ _
    (trivialDmStackGroupAction_smul_eq_proj G F)
    (groupSchemeActionProductChangeGroup_snd ρ.hom.hom (OnBase F)).symm _ _ _ _ c' _ _
    hbefore (hafter θ) (OnBase X).toBase _ (groupToBase (G := G.X))
    (actionProductBaseCell G X _ rfl)
    (actionProductBaseCell G X _ (Over.w (coherentActionMorphism (A.restrictGroup (yonedaGrp.map ρ)))))
    (groupSchemeActionProductChangeGroup_snd ρ.hom.hom (OnBase X)).symm cart (H.of_heq hL)

end HodgeAtoms
