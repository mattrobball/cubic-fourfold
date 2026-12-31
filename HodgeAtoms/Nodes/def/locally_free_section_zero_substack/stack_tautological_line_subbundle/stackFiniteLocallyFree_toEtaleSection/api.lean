module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_presheaf_is_sheaf
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.ProjectiveSections
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.RestrictScalarsEquivalence
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafifyUnitIso

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
variable {Y : StackInGroupoids.{u}}

/-- Changing scalars across an isomorphism and sheafifying leaves a module presheaf that
is already a sheaf unchanged, as witnessed by the composite of the two units. -/
private theorem isIso_changeScalarsSheafify_unit
    {C : Type (u + 1)} [Category.{u + 1} C] {J : GrothendieckTopology C}
    {R₀ : Cᵒᵖ ⥤ RingCat.{u + 1}} {R : Sheaf J RingCat.{u + 1}}
    (θ : R₀ ⟶ R.obj) [IsIso θ]
    [(PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) θ).IsRightAdjoint]
    [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [Presheaf.IsLocallyInjective J (𝟙 R.obj)] [Presheaf.IsLocallySurjective J (𝟙 R.obj)]
    (P : PresheafOfModules.{u + 1} R₀) (hP : Presheaf.IsSheaf J P.presheaf) :
    let A := PresheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) θ
    let Q := (PresheafOfModules.pullback.{u + 1} (F := 𝟭 _) θ).obj P
    IsIso (A.unit.app P ≫ (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) θ).map
      ((PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app Q)) := by
  intro A Q
  let G := PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) θ
  let e := Stacks.PresheafOfModules.restrictScalarsEquivalence.{u + 1}
    θ (inv θ) (IsIso.hom_inv_id θ) (IsIso.inv_hom_id θ)
  have hG : e.functor ≅ G := Iso.refl _
  have : G.IsEquivalence := Functor.isEquivalence_of_iso hG
  have hu : IsIso (A.unit.app P) := A.isIso_unit_app_of_iso (G.objObjPreimageIso P).symm
  let q : P.presheaf ≅ Q.presheaf :=
    (PresheafOfModules.toPresheaf R₀).mapIso (asIso (A.unit.app P)) ≪≫
      (PresheafOfModules.pushforwardCompToPresheaf (F := 𝟭 _) θ).app Q ≪≫
      Functor.leftUnitor Q.presheaf
  have hQ : Presheaf.IsSheaf J Q.presheaf := (Presheaf.isSheaf_of_iso_iff q).1 hP
  let u₂ := (PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)).unit.app Q
  have hu₂ : IsIso u₂ :=
    (Stacks.PresheafOfModules.isIso_iff_isIso_app u₂).2 fun U =>
      (ConcreteCategory.isIso_iff_bijective _).2
        (Stacks.PresheafOfModules.bijective_unit_app_app_of_isSheaf (𝟙 R.obj) Q hQ U)
  change IsIso (A.unit.app P ≫ G.map u₂)
  infer_instance

/-- The canonical unit from the small étale presheaf of a Cartesian finite locally free
module to its associated small étale sheaf of modules is an isomorphism, because the
structure presheaf and the underlying module presheaf are already sheaves. -/
theorem stackFiniteLocallyFree_toEtaleUnit_isIso (M : StackFiniteLocallyFreeModule Y) :
    IsIso (stackFiniteLocallyFree_toEtaleUnit M) := by
  let K := etaleTopology Y.toSchPseudofunctor
  let R := structureSheaf Y.toSchPseudofunctor
  let R₀ := structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat
  let θ : R₀ ⟶ R.obj := toSheafify K R₀
  have hθ : IsIso θ := isIso_toSheafify K (structurePresheaf_isSheaf Y)
  have : Presheaf.IsLocallyInjective K (𝟙 R.obj) :=
    ⟨fun a b h => by
      have hab : a = b := h
      subst hab
      have htop : Presheaf.equalizerSieve (F := R.obj) a a = ⊤ := by
        ext X g
        simp [Presheaf.equalizerSieve]
      rw [htop]
      exact GrothendieckTopology.top_mem _ _⟩
  have : Presheaf.IsLocallySurjective K (𝟙 R.obj) := inferInstance
  exact isIso_changeScalarsSheafify_unit θ (stackFiniteLocallyFree_etalePresheaf M.carrier)
    (stackFiniteLocallyFree_etalePresheaf_isSheaf M.carrier)

/-- Étale sheafification does not change sections of a Cartesian module on a
stack in groupoids because the structure presheaf and the underlying module presheaf are already sheaves. -/
theorem stackFiniteLocallyFree_toEtaleSection_bijective
    (M : StackFiniteLocallyFreeModule Y)
    (W : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ) :
    Function.Bijective (stackFiniteLocallyFree_toEtaleSection M W) := by
  let K := etaleTopology Y.toSchPseudofunctor
  let R := structureSheaf Y.toSchPseudofunctor
  let R₀ := structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat
  let θ : R₀ ⟶ R.obj := toSheafify K R₀
  have hθ : IsIso θ := isIso_toSheafify K (structurePresheaf_isSheaf Y)
  have : Presheaf.IsLocallyInjective K (𝟙 R.obj) :=
    ⟨fun a b h => by
      have hab : a = b := h
      subst hab
      have htop : Presheaf.equalizerSieve (F := R.obj) a a = ⊤ := by
        ext X g
        simp [Presheaf.equalizerSieve]
      rw [htop]
      exact GrothendieckTopology.top_mem _ _⟩
  have : Presheaf.IsLocallySurjective K (𝟙 R.obj) := inferInstance
  have hUnit : IsIso (stackFiniteLocallyFree_toEtaleUnit M) := by
    exact isIso_changeScalarsSheafify_unit θ (stackFiniteLocallyFree_etalePresheaf M.carrier)
      (stackFiniteLocallyFree_etalePresheaf_isSheaf M.carrier)
  have := (Stacks.PresheafOfModules.isIso_iff_isIso_app
    (stackFiniteLocallyFree_toEtaleUnit M)).1 hUnit W
  exact ConcreteCategory.bijective_of_isIso ((stackFiniteLocallyFree_toEtaleUnit M).app W)

end HodgeAtoms.Stack
