module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition

/-!
# A module with a map onto the moving part of a linearization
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

/-- A linearization of `M`, for the trivial action of the split torus of rank `r`, for which the map
`d : C ⟶ M` identifies `C` with the moving part of `M`. -/
structure MovingLinearization (r : ℕ) {S : Scheme.{u}}
    {F : FppfSliceStack S} (hF : IsDeligneMumford (OnBase F).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)).X)
    (hGGF : IsDeligneMumford (tripDom (G := (splitTorusOver S (ULift.{u} (Fin r))).X) (OnBase F).toBase))
    {C M : DifferentialStackModules (OnBase F).X} (d : C ⟶ M) where
  /-- The linearization. -/
  linearization : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hF
    (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) hGF hGGF M
  /-- The module is quasi-coherent. -/
  isQuasicoherent : SheafOfModules.isQuasicoherent
    (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) M
  /-- The source of `d` is the moving part. -/
  iso : C ≅ moduleMovingSubsheaf r F hF M isQuasicoherent linearization
  /-- The map `d` is the inclusion of the moving part. -/
  iso_comp : iso.hom ≫ moduleMovingSubsheafInclusion r F hF M isQuasicoherent linearization = d

/-- The differential of equivariant conormal data identifies the conormal module with the moving
part of the module of differentials. -/
def EquivariantConormalDifferentialData.IsMoving (r : ℕ) {S : Scheme.{u}}
    {F : FppfSliceStack S} {hF : IsDeligneMumford (OnBase F).X}
    {hGF : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)).X}
    {hGGF : IsDeligneMumford
      (tripDom (G := (splitTorusOver S (ULift.{u} (Fin r))).X) (OnBase F).toBase)}
    (D : EquivariantConormalDifferentialData hF
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) hGF hGGF) : Prop :=
  ∃ (qc : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) D.differentials)
    (u : D.conormal ≅ moduleMovingSubsheaf r F hF D.differentials qc D.differentialsLinearization),
    u.hom ≫ moduleMovingSubsheafInclusion r F hF D.differentials qc D.differentialsLinearization =
      D.differential

/-- The defining condition of `EquivariantConormalDifferentialData.IsMoving`. -/
theorem EquivariantConormalDifferentialData.isMoving_iff (r : ℕ) {S : Scheme.{u}}
    {F : FppfSliceStack S} {hF : IsDeligneMumford (OnBase F).X}
    {hGF : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)).X}
    {hGGF : IsDeligneMumford
      (tripDom (G := (splitTorusOver S (ULift.{u} (Fin r))).X) (OnBase F).toBase)}
    (D : EquivariantConormalDifferentialData hF
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) hGF hGGF) :
    D.IsMoving r ↔ ∃ (qc : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) D.differentials)
    (u : D.conormal ≅ moduleMovingSubsheaf r F hF D.differentials qc D.differentialsLinearization),
    u.hom ≫ moduleMovingSubsheafInclusion r F hF D.differentials qc D.differentialsLinearization =
      D.differential :=
  Iff.rfl

/-- Equivariant conormal data whose modules and differential are equal to given ones, with conormal
module the moving part, give a linearization of the given module with the given moving part. -/
theorem EquivariantConormalDifferentialData.exists_moving_of_eq (r : ℕ) {S : Scheme.{u}}
    {F : FppfSliceStack S} (hF : IsDeligneMumford (OnBase F).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)).X)
    (hGGF : IsDeligneMumford
      (tripDom (G := (splitTorusOver S (ULift.{u} (Fin r))).X) (OnBase F).toBase))
    (D : EquivariantConormalDifferentialData hF
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) hGF hGGF)
    {C M : DifferentialStackModules (OnBase F).X} {d : C ⟶ M}
    (hC : D.conormal = C) (hM : D.differentials = M) (hd : HEq D.differential d)
    (hmov : D.IsMoving r) :
    ∃ L : MovingLinearization r hF hGF hGGF d,
      HEq L.linearization.lin D.differentialsLinearization.lin := by
  rcases D with ⟨C', M', df, cl, dl⟩
  obtain ⟨qc, u, hu⟩ := (EquivariantConormalDifferentialData.isMoving_iff r _).mp hmov
  dsimp only at hC hM hd qc u hu
  subst hC
  subst hM
  obtain rfl := eq_of_heq hd
  exact ⟨⟨dl, qc, u, hu⟩, HEq.rfl⟩

end HodgeAtoms
