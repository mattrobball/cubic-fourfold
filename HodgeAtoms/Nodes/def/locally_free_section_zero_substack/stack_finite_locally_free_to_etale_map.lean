module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Apply the Cartesian morphism to each component of an étale section. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.0.HodgeAtoms.Stack.stackFiniteLocallyFree_toEtalePresheafMap"]
def stackFiniteLocallyFree_toEtalePresheafMap {Y : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Y} (δ : M₀.carrier ⟶ M₁.carrier) :
    stackFiniteLocallyFree_etalePresheaf M₀.carrier ⟶
      stackFiniteLocallyFree_etalePresheaf M₁.carrier :=
    { app := fun U =>
        let τ : etaleSectionsFunctor M₀.carrier U.unop ⋙ forget _ ⟶
            etaleSectionsFunctor M₁.carrier U.unop ⋙ forget _ :=
          { app := fun j => ↾fun (x : M₀.carrier.val.obj (op (etaleElemToCoGroth U.unop j))) =>
              ((δ.val.app (op (etaleElemToCoGroth U.unop j))).hom x :
                M₁.carrier.val.obj (op (etaleElemToCoGroth U.unop j)))
            naturality := fun {j j'} g => by
              ext x
              exact congrArg (fun f => f.hom x)
                (δ.val.naturality (etaleElemHomToCoGroth U.unop g).op) }
        ModuleCat.ofHom
          { toFun := fun s =>
              let t := (Functor.sectionsFunctor _).map τ
                (⟨s.1, fun {_ _} g => s.2 g⟩ : (etaleSectionsFunctor M₀.carrier U.unop ⋙ forget _).sections)
              ⟨t.val, t.property⟩
            map_add' := fun s t => by
              apply Subtype.ext
              funext j
              let componentMap := (δ.val.app (op (etaleElemToCoGroth U.unop j))).hom
              conv_rhs => rw [Submodule.coe_add, Pi.add_apply]
              change componentMap ((s + t).1 j) =
                componentMap (s.1 j) + componentMap (t.1 j)
              rw [Submodule.coe_add, Pi.add_apply]
              exact componentMap.map_add (s.1 j) (t.1 j)
            map_smul' := fun r s => by
              apply Subtype.ext
              funext j
              let componentMap := (δ.val.app (op (etaleElemToCoGroth U.unop j))).hom
              conv_rhs => rw [Submodule.coe_smul, Pi.smul_apply]
              change componentMap ((r • s).1 j) =
                etaleGlobalEval U.unop j r • componentMap (s.1 j)
              rw [Submodule.coe_smul, Pi.smul_apply]
              change componentMap (etaleGlobalEval U.unop j r •
                (show M₀.carrier.val.obj (op (etaleElemToCoGroth U.unop j)) from s.1 j)) = _
              exact componentMap.map_smul _ _ }
      naturality := fun {U W} f => by
        apply ModuleCat.hom_ext
        ext s
        apply Subtype.ext
        funext j
        exact congrArg (fun h => h.hom (s.1 ((NatTrans.mapElements f.unop.φ.hom).obj j)))
          (δ.val.naturality (etaleSiteHomToCoGroth f.unop j).op) }

private theorem stackFiniteLocallyFree_toEtalePresheafMap_zero {Y : StackInGroupoids.{u}}
    {M N : StackFiniteLocallyFreeModule Y} :
    stackFiniteLocallyFree_toEtalePresheafMap (0 : M.carrier ⟶ N.carrier) = 0 := by
  ext U x
  apply Subtype.ext
  funext j
  rfl

/-- Extend the scalars of the presheaf of étale sections and sheafify it. -/
private def stackEtaleModuleSheafification (Y : StackInGroupoids.{u}) :
    PresheafOfModules.{u + 1}
      (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat) ⥤
      SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor) :=
  let R := structureSheaf Y.toSchPseudofunctor
  let hInj : Presheaf.IsLocallyInjective (etaleTopology Y.toSchPseudofunctor) (𝟙 R.obj) :=
    ⟨fun x y h => by
      have hxy : x = y := h
      subst hxy
      have htop : Presheaf.equalizerSieve (F := R.obj) x x = ⊤ := by
        ext W g; simp [Presheaf.equalizerSieve]
      rw [htop]; exact GrothendieckTopology.top_mem _ _⟩
  let hSurj : Presheaf.IsLocallySurjective (etaleTopology Y.toSchPseudofunctor) (𝟙 R.obj) :=
    ⟨fun s => by
      have htop : Presheaf.imageSieve (𝟙 R.obj) s = ⊤ := by
        ext W g; simp [Presheaf.imageSieve]
      rw [htop]; exact GrothendieckTopology.top_mem _ _⟩
  let sh := @PresheafOfModules.sheafification.{u + 1} _ _ (etaleTopology Y.toSchPseudofunctor)
    R.obj R (𝟙 R.obj) hInj hSurj _ _
  (PresheafOfModules.pullback.{u + 1} (F := 𝟭 _)
      (toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)) ⋙ sh)

private theorem stackEtaleModuleSheafification_preservesZero (Y : StackInGroupoids.{u}) :
    (stackEtaleModuleSheafification Y).PreservesZeroMorphisms := by
  let R := structureSheaf Y.toSchPseudofunctor
  let α := toSheafify (etaleTopology Y.toSchPseudofunctor)
    (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
  let adj₁ := PresheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) α
  let adj₂ := PresheafOfModules.sheafificationAdjunction.{u + 1} (𝟙 R.obj)
  haveI : (stackEtaleModuleSheafification Y).IsLeftAdjoint := (adj₁.comp adj₂).isLeftAdjoint
  exact Functor.preservesZeroMorphisms_of_preserves_initial_object

/-- The morphism of small étale sheaves of modules on `Y_et` induced by a morphism between
Cartesian finite locally free modules on the big fppf site of `Y`. -/
@[blueprint "stack_finite_locally_free_to_etale_map"]
def stackFiniteLocallyFree_toEtaleMap {Y : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Y} (δ : M₀.carrier ⟶ M₁.carrier) :
    stackFiniteLocallyFree_toEtale M₀ ⟶ stackFiniteLocallyFree_toEtale M₁ :=
  (stackEtaleModuleSheafification Y).map (stackFiniteLocallyFree_toEtalePresheafMap δ)

/-- Restriction of a Cartesian module morphism to the small étale site preserves zero. -/
theorem stackFiniteLocallyFree_toEtaleMap_zero {Y : StackInGroupoids.{u}}
    {M N : StackFiniteLocallyFreeModule Y} :
    stackFiniteLocallyFree_toEtaleMap (0 : M.carrier ⟶ N.carrier) = 0 := by
  letI := stackEtaleModuleSheafification_preservesZero Y
  change (stackEtaleModuleSheafification Y).map (stackFiniteLocallyFree_toEtalePresheafMap _) = 0
  rw [stackFiniteLocallyFree_toEtalePresheafMap_zero, Functor.map_zero]

/-- Restriction of a Cartesian module morphism to the small étale site preserves identities. -/
@[blueprint "HodgeAtoms.Stack.stackFiniteLocallyFree_toEtaleMap_id"]
theorem stackFiniteLocallyFree_toEtaleMap_id {Y : StackInGroupoids.{u}}
    (M : StackFiniteLocallyFreeModule Y) :
    stackFiniteLocallyFree_toEtaleMap (𝟙 M.carrier) =
      𝟙 (stackFiniteLocallyFree_toEtale M) := by
  have hpre :
      stackFiniteLocallyFree_toEtalePresheafMap (𝟙 M.carrier) =
        𝟙 (stackFiniteLocallyFree_etalePresheaf M.carrier) := by
    ext U x
    apply Subtype.ext
    funext j
    rfl
  exact (congrArg (stackEtaleModuleSheafification Y).map hpre).trans
    ((stackEtaleModuleSheafification Y).map_id _)

/-- Restriction of a Cartesian module morphism to the small étale site preserves composition. -/
@[blueprint "HodgeAtoms.Stack.stackFiniteLocallyFree_toEtaleMap_comp"]
theorem stackFiniteLocallyFree_toEtaleMap_comp {Y : StackInGroupoids.{u}}
    {M₀ M₁ M₂ : StackFiniteLocallyFreeModule Y}
    (δ₁ : M₀.carrier ⟶ M₁.carrier) (δ₂ : M₁.carrier ⟶ M₂.carrier) :
    stackFiniteLocallyFree_toEtaleMap (δ₁ ≫ δ₂) =
      stackFiniteLocallyFree_toEtaleMap δ₁ ≫ stackFiniteLocallyFree_toEtaleMap δ₂ := by
  change (stackEtaleModuleSheafification Y).map (stackFiniteLocallyFree_toEtalePresheafMap _) =
    (stackEtaleModuleSheafification Y).map (stackFiniteLocallyFree_toEtalePresheafMap _) ≫
      (stackEtaleModuleSheafification Y).map (stackFiniteLocallyFree_toEtalePresheafMap _)
  rw [← Functor.map_comp]
  congr 1

/-- The component of the presheaf morphism induced by a Cartesian module morphism at an
element of an étale object is the component of the given morphism at the corresponding
test-scheme point. -/
theorem stackFiniteLocallyFree_toEtalePresheafMap_app_apply {Y : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Y} (δ : M₀.carrier ⟶ M₁.carrier)
    (V : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M₀.carrier V.unop))
    (j : V.unop.V.obj.Elements) :
    (((stackFiniteLocallyFree_toEtalePresheafMap δ).app V).hom s).1 j =
      (δ.val.app (op (etaleElemToCoGroth V.unop j))).hom (s.1 j) := by
  delta stackFiniteLocallyFree_toEtalePresheafMap
  rfl

end HodgeAtoms.Stack
