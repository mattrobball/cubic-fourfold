module

public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual
public import StacksFrontier.AlgebraicGeometry.Stacks.Sheaves.StackificationModulesAnyUniverse
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.atlas_sheaf
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.atlas_bundle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.dense_extension
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoverDenseSheafifyLocal

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A compatible extension of the restrictions of an atlas bundle to all
arrows over the quotient descends, with the prescribed action of the cell. -/
theorem exists_bundle_of_inducedAtlas {F P Q : StackInGroupoids.{u}}
    (t : StackInGroupoids.Hom F Q) (p a : StackInGroupoids.Hom P F)
    (cell : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ a ≫ t)
    (cover : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : F.toSchPseudofunctor.CoGrothendieck) (f : (map t).obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base)
    (E : StackFiniteLocallyFreeModule F) (r : ℕ)
    (hr : ∀ y s, (E.pullback y).rank s = r)
    (c : (stackFiniteLocallyFree_pullback a E).carrier ⟶
      (stackFiniteLocallyFree_pullback p E).carrier)
    (N : PresheafOfModules.{u} ((inducedFunctor (map t).obj).op ⋙
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Q.toSchPseudofunctor Q.isGroupoid)).obj))
    (i : E.carrier.val ≅ (PresheafOfModules.pushforward₀
      (Stacks.CategoryTheory.Functor.toInducedCategory (map t)) _).obj N)
    (hi : ∀ (y : P.toSchPseudofunctor.CoGrothendieck)
      (v : E.carrier.val.obj (op ((map a).obj y))),
      N.map (InducedCategory.homMk (F := (map t).obj) (X := (map p).obj y)
        (Y := (map a).obj y) (squareCellComponent p t a t cell y)).op
        (i.hom.app (op ((map a).obj y)) v) =
      i.hom.app (op ((map p).obj y)) (c.val.app (op y) v)) :
    ∃ (D : StackFiniteLocallyFreeModule Q)
      (e : E.carrier ≅ (stackFiniteLocallyFree_pullback t D).carrier),
      stackFiniteLocallyFree_pullbackMap a e.hom ≫
        stackModuleCellMap (W := P) (F := F) (Z := F) (X := Q) p t a t cell D =
      c ≫ stackFiniteLocallyFree_pullbackMap p e.hom := by
  let I := inducedFunctor (map t).obj
  let L := Stacks.CategoryTheory.Functor.toInducedCategory (map t)
  let K := (Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor).restrictedTopology
    Scheme.fppfTopology
  let J := I.inducedTopology K
  let R := TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf Q.toSchPseudofunctor Q.isGroupoid)
  have cov : ∀ x, ∃ (y : InducedCategory _ (map t).obj) (m : I.obj y ⟶ x),
      Sieve.generate (Presieve.singleton m) ∈ K x := by
    intro x
    obtain ⟨y, m, hf, hp, hs⟩ := cover x
    refine ⟨y, m, Functor.mem_restrictedTopology_of_functorPushforward_mem ?_⟩
    have h : Presieve.ofArrows (fun _ : Unit => y.base) (fun _ => m.base) ∈
        Scheme.fppfPrecoverage x.base :=
      (Scheme.ofArrows_mem_precoverage_iff _).mpr
        ⟨fun s => ⟨(), hs.surj s⟩, fun _ => ⟨hf, hp⟩⟩
    refine Scheme.fppfTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck h)
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨j⟩
    exact ⟨_, m, 𝟙 _, Sieve.le_generate _ _ _ (Presieve.singleton_self m),
      (Category.id_comp _).symm⟩
  have : I.IsCoverDense K := ⟨fun x => by
    obtain ⟨y, m, hm⟩ := cov x
    refine K.superset_covering ?_ hm
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨⟩
    exact Presieve.in_coverByImage I m⟩
  have hN : Presheaf.IsSheaf J N.presheaf := by
    apply isSheaf_inducedAtlas_of_restriction t
    rw [← Stacks.PresheafOfModules.presheaf_pushforward₀Obj]
    exact (Presheaf.isSheaf_of_iso_iff
      ((PresheafOfModules.toPresheaf _).mapIso i)).mp E.carrier.isSheaf
  let N' : SheafOfModules.{u} ((I.sheafPushforwardContinuous RingCat.{u} J K).obj R) :=
    ⟨N, hN⟩
  obtain ⟨M, ⟨j⟩⟩ := exists_moduleExtension_of_singleton_covers J K I cov R N'
  let u : N ≅ (PresheafOfModules.pushforward₀ I _).obj M.val :=
    (SheafOfModules.forget _).mapIso j.symm
  obtain ⟨D, hD, _⟩ := exists_stackBundle_of_atlas_restriction t cover M E r hr
    (((PresheafOfModules.pushforward₀ L _).mapIso u.symm) ≪≫ i.symm)
  subst M
  let b : E.carrier.val ≅ (stackFiniteLocallyFree_pullback t D).carrier.val :=
    i ≪≫ (PresheafOfModules.pushforward₀ L _).mapIso u
  let e : E.carrier ≅ (stackFiniteLocallyFree_pullback t D).carrier :=
    ⟨⟨b.hom⟩, ⟨b.inv⟩, SheafOfModules.hom_ext b.hom_inv_id,
      SheafOfModules.hom_ext b.inv_hom_id⟩
  refine ⟨D, e, SheafOfModules.hom_ext ?_⟩
  rw [SheafOfModules.comp_val, SheafOfModules.comp_val,
    stackFiniteLocallyFree_pullbackMap_val, stackFiniteLocallyFree_pullbackMap_val]
  apply PresheafOfModules.hom_ext
  intro y
  rw [PresheafOfModules.comp_app, PresheafOfModules.comp_app, stackModuleCellMap_val_app]
  refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
  have nat := PresheafOfModules.naturality_apply u.hom
    (InducedCategory.homMk (F := (map t).obj) (X := (map p).obj y.unop)
      (Y := (map a).obj y.unop) (squareCellComponent p t a t cell y.unop)).op
    (i.hom.app (op ((map a).obj y.unop)) v)
  rw [hi] at nat
  exact nat.symm

end HodgeAtoms.Stack
