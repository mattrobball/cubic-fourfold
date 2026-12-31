module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory
section EtaleRestriction

variable {Y : StackInGroupoids.{u}}

/-- The canonical adjunction unit from the small étale presheaf of a Cartesian finite locally free
module to its associated small étale sheaf of modules. -/
def stackFiniteLocallyFree_toEtaleUnit (F : StackFiniteLocallyFreeModule Y) :
    stackFiniteLocallyFree_etalePresheaf F.carrier ⟶
      (PresheafOfModules.pushforward (F := 𝟭 _)
        (toSheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat))).obj
        ((PresheafOfModules.restrictScalars (𝟙 (structureSheaf Y.toSchPseudofunctor).obj)).obj
          (stackFiniteLocallyFree_toEtale F).val) := by
  let R := structureSheaf Y.toSchPseudofunctor
  let φ := toSheafify (etaleTopology Y.toSchPseudofunctor)
    (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
  let hInj : Presheaf.IsLocallyInjective (etaleTopology Y.toSchPseudofunctor) (𝟙 R.obj) :=
    ⟨fun a b h => by
      have hab : a = b := h
      subst hab
      have htop : Presheaf.equalizerSieve (F := R.obj) a a = ⊤ := by
        ext W g; simp [Presheaf.equalizerSieve]
      rw [htop]; exact GrothendieckTopology.top_mem _ _⟩
  let hSurj : Presheaf.IsLocallySurjective (etaleTopology Y.toSchPseudofunctor) (𝟙 R.obj) :=
    ⟨fun s => by
      have htop : Presheaf.imageSieve (𝟙 R.obj) s = ⊤ := by
        ext W g; simp [Presheaf.imageSieve]
      rw [htop]; exact GrothendieckTopology.top_mem _ _⟩
  let u1 := (PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 _) φ).unit.app
    (stackFiniteLocallyFree_etalePresheaf F.carrier)
  let u2 := (@PresheafOfModules.sheafificationAdjunction.{u + 1} _ _
    (etaleTopology Y.toSchPseudofunctor) R.obj R (𝟙 R.obj) hInj hSurj _ _).unit.app
    ((PresheafOfModules.pullback.{u + 1} (F := 𝟭 _) φ).obj (stackFiniteLocallyFree_etalePresheaf F.carrier))
  exact u1 ≫ (PresheafOfModules.pushforward (F := 𝟭 _) φ).map u2

end EtaleRestriction

section EtaleRestriction

variable {Y : StackInGroupoids.{u}}

/-- Evaluate the canonical adjunction unit `stackFiniteLocallyFree_toEtaleUnit` on a compatible
section in `ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier W.unop)` — the carrier
of the evaluation at `W` of the small étale restriction presheaf
`stackFiniteLocallyFree_etalePresheaf F.carrier` — landing directly in
`(stackFiniteLocallyFree_toEtale F).val.obj W`. -/
def stackFiniteLocallyFree_toEtaleSection (F : StackFiniteLocallyFreeModule Y)
    (W : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier W.unop)) :
    (stackFiniteLocallyFree_toEtale F).val.obj W :=
  (stackFiniteLocallyFree_toEtaleUnit F).app W s

/-- Additivity of `stackFiniteLocallyFree_toEtaleSection` in the compatible section. -/
theorem stackFiniteLocallyFree_toEtaleSection_add (F : StackFiniteLocallyFreeModule Y)
    (W : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ)
    (s t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier W.unop)) :
    stackFiniteLocallyFree_toEtaleSection F W (s + t) =
      stackFiniteLocallyFree_toEtaleSection F W s +
        stackFiniteLocallyFree_toEtaleSection F W t :=
  map_add ((stackFiniteLocallyFree_toEtaleUnit F).app W).hom s t

/-- Scalar-linearity of `stackFiniteLocallyFree_toEtaleSection` in the compatible section,
with scalars transported along the sheafification map of the structure presheaf. -/
theorem stackFiniteLocallyFree_toEtaleSection_smul (F : StackFiniteLocallyFreeModule Y)
    (W : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ)
    (r : globalFunctions W.unop.V.obj)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier W.unop)) :
    stackFiniteLocallyFree_toEtaleSection F W (r • s) =
      @HSMul.hSMul ((structureSheaf Y.toSchPseudofunctor).obj.obj W)
        ((stackFiniteLocallyFree_toEtale F).val.obj W) _ _
        (((toSheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app W).hom r)
        (stackFiniteLocallyFree_toEtaleSection F W s) :=
  by
  simp only [stackFiniteLocallyFree_toEtaleSection]
  exact ((stackFiniteLocallyFree_toEtaleUnit F).app W).hom.map_smul_of_tower
    (R := (((structurePresheaf Y.toSchPseudofunctor ⋙
      forget₂ CommRingCat RingCat).obj W))) r s

/-- Naturality of `stackFiniteLocallyFree_toEtaleSection` in `W`: restricting a compatible
section along `f : W ⟶ W'` and then applying the small étale restriction agrees with applying
it first and then restricting along `f` in the small étale sheaf. -/
theorem stackFiniteLocallyFree_toEtaleSection_naturality (F : StackFiniteLocallyFreeModule Y)
    {W W' : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ} (f : W ⟶ W')
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier W.unop)) :
    stackFiniteLocallyFree_toEtaleSection F W'
        ((stackFiniteLocallyFree_etalePresheaf F.carrier).map f s) =
      (stackFiniteLocallyFree_toEtale F).val.map f
        (stackFiniteLocallyFree_toEtaleSection F W s) := by
  have h := ConcreteCategory.congr_hom
    ((stackFiniteLocallyFree_toEtaleUnit F).naturality f) s
  exact h

end EtaleRestriction

end HodgeAtoms.Stack
