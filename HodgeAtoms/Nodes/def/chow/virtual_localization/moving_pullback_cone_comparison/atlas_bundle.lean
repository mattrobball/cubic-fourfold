module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.over_post_site_equiv
import HodgeAtoms.Nodes.«def».stack_layer.stack_module_of_fppf_local
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoverDenseSheafifyLocal

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Detect a Cartesian bundle on a covering atlas. A comparison on the atlas
gives a comparison on the entire slice over every atlas object. -/
theorem exists_stackBundle_of_atlas_restriction {F Q : StackInGroupoids.{u}}
    (t : StackInGroupoids.Hom F Q)
    (cover : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : F.toSchPseudofunctor.CoGrothendieck)
        (f : (Pseudofunctor.CoGrothendieck.map t).obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base)
    (M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Q.toSchPseudofunctor Q.isGroupoid)))
    (E : StackFiniteLocallyFreeModule F) (r : ℕ)
    (hr : ∀ y s, (E.pullback y).rank s = r)
    (e : (PresheafOfModules.pushforward₀ (Pseudofunctor.CoGrothendieck.map t) _).obj M.val ≅
      E.carrier.val) :
    ∃ D : StackFiniteLocallyFreeModule Q, D.carrier = M ∧
      ∀ x s, (D.pullback x).rank s = r := by
  have reflectIso {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
      (G : C ⥤ D) [G.IsEquivalence] {R : Dᵒᵖ ⥤ RingCat.{u}}
      (U V : PresheafOfModules.{u} R)
      (i : (PresheafOfModules.pushforward₀ G R).obj U ≅
        (PresheafOfModules.pushforward₀ G R).obj V) : Nonempty (U ≅ V) := by
    have : G.IsCoverDense ⊥ := ⟨fun d => by
      let a := G.objObjPreimageIso d
      have ht : Sieve.coverByImage G d = ⊤ :=
        Sieve.id_mem_iff_eq_top.mp ⟨⟨G.objPreimage d, a.inv, a.hom, a.inv_hom_id⟩⟩
      rw [ht]
      exact GrothendieckTopology.top_mem _ _⟩
    let H := PresheafOfModules.pushforward₀ G R
    have bij (U V : PresheafOfModules.{u} R) :
        Function.Bijective (fun f : U ⟶ V => H.map f) :=
      Stacks.PresheafOfModules.bijective_pushforward₀_map (G := G)
        (Presheaf.isSheaf_bot V.presheaf)
    obtain ⟨f, hf⟩ := (bij U V).surjective i.hom
    obtain ⟨g, hg⟩ := (bij V U).surjective i.inv
    change H.map f = i.hom at hf
    change H.map g = i.inv at hg
    refine ⟨⟨f, g, (bij U U).injective ?_, (bij V V).injective ?_⟩⟩
    · change H.map (f ≫ g) = H.map (𝟙 U)
      rw [H.map_comp, hf, hg, i.hom_inv_id, H.map_id]
    · change H.map (g ≫ f) = H.map (𝟙 V)
      rw [H.map_comp, hf, hg, i.inv_hom_id, H.map_id]
  let T := Pseudofunctor.CoGrothendieck.map t
  apply exists_stackFiniteLocallyFree_of_fppf_local r M
  intro x
  obtain ⟨y, f, hf, hp, hs⟩ := cover x
  refine ⟨PUnit, fun _ => T.obj y, fun _ => f, fun _ => E.pullback y,
    (Scheme.ofArrows_mem_precoverage_iff _).mpr
      ⟨fun s => ⟨PUnit.unit, hs.surj s⟩, fun _ => ⟨hf, hp⟩⟩, fun _ => hr y, fun _ => ?_⟩
  have := overPost_map_isEquivalence t y
  apply reflectIso (Over.post T (X := y))
  exact (PresheafOfModules.pushforward₀ (Over.forget y) _).mapIso e ≪≫ E.pullbackIso y

end HodgeAtoms.Stack
