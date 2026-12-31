module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.differentials_compat
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.moving_linearization
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_differential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.square_pullback_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification.linearization.api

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
open CategoryTheory.Pseudofunctor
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

/-- The isomorphism of the linearization of the restricted differentials in coherent conormal data
corresponds, around the squares of projections and of actions, to the pullbacks of functions. -/
theorem IsCoherentFixedConormal.restrictsDifferentials (r : ℕ) {S : Scheme.{u}} {F X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))) X.val)
    (α : (BaseAct(splitTorusOver S (ULift.{u} (Fin r)),F)).action ⟶ A.action)
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
      sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
        (show F.val ⟶ X.val from
          (BaseAct(splitTorusOver S (ULift.{u} (Fin r)),F)).restrict ▸ A.restrict ▸
            (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase X)).X)
    (hGGF : IsDeligneMumford
      (tripDom (G := (splitTorusOver S (ULift.{u} (Fin r))).X) (OnBase F).toBase))
    (D : EquivariantConormalDifferentialData hF
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) hGF hGGF)
    (hD : IsCoherentFixedConormal A α i e vertical hF hX hGF hGX hGGF D) :
    let G := splitTorusOver S (ULift.{u} (Fin r))
    let prF := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
    let prX := groupSchemeActionProjectionPseudofunctor G.X (OnBase X)
    let fst := actFst (G := G.X) (OnBase X).toBase
    IsTwoCartesian prX fst (OnBase X).toBase (groupToBase (G := G.X)) ∧
      RestrictsDifferentials hF hX hGF hGX i.left (groupSchemeActionProductMap G.X i).left
        prX (coherentActionMorphism A).left prF prF
        (eqc (groupSchemeActionProductMap_projections G.X i).2.symm)
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (trivialCoherentActionUnitCell G F)
          i.left ≪≫ coherentActionMorphismCell (BaseAct(G,F)) A α i e vertical)
        (OnBase X).toBase fst D.differentialsLinearization.lin := by
  intro G prF prX fst
  have hspec := (IsCoherentFixedConormal_def A α i e vertical hF hX hGF hGX hGGF D).mp hD
  have hLin := (IsCoherentFixedConormalLinearization_def A α i e vertical hF hX hGF hGX hGGF D).mp
    hspec.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨hspec.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
  refine Exists.elim hLin fun _ hLin₁ => ?_
  refine Exists.elim hLin₁ fun _ hLin₂ => ?_
  refine Exists.elim hLin₂.2 fun x hx => ?_
  refine Exists.elim hx fun y hy => ?_
  exact RestrictsDifferentials.of_descent hF hX hGF hGX i.left _ prX _ prF prF _ _ _ fst _ x y
    hy.1 hy.2.1 hy.2.2

/-- Coherent conormal data whose conormal module is the moving part give a linearization of the
restricted differentials whose moving part is the conormal module of the map. -/
theorem IsCoherentFixedConormal.exists_movingLinearization (r : ℕ) {S : Scheme.{u}} {F X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))) X.val)
    (α : (BaseAct(splitTorusOver S (ULift.{u} (Fin r)),F)).action ⟶ A.action)
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
      sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
        (show F.val ⟶ X.val from
          (BaseAct(splitTorusOver S (ULift.{u} (Fin r)),F)).restrict ▸ A.restrict ▸
            (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase X)).X)
    (hGGF : IsDeligneMumford
      (tripDom (G := (splitTorusOver S (ULift.{u} (Fin r))).X) (OnBase F).toBase))
    (D : EquivariantConormalDifferentialData hF
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) hGF hGGF)
    (hD : IsCoherentFixedConormal A α i e vertical hF hX hGF hGX hGGF D)
    (hmov : D.IsMoving r) :
    ∃ L : MovingLinearization r hF hGF hGGF
        (dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i.left (OnBase X).toBase),
      HEq L.linearization.lin D.differentialsLinearization.lin := by
  have hspec := (IsCoherentFixedConormal_def A α i e vertical hF hX hGF hGX hGGF D).mp hD
  exact EquivariantConormalDifferentialData.exists_moving_of_eq r hF hGF hGGF D
    hspec.2.2.1 hspec.2.2.2.1 hspec.2.2.2.2.1 hmov

end HodgeAtoms
