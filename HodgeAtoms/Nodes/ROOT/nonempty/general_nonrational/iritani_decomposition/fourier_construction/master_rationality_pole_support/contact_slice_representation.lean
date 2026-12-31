module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans

import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.affine_module_torsor
import TauCeti.AlgebraicGeometry.Sites.Big.FullyFaithful
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoverDenseSheafifyLocal

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- A representation of the carrier on a slice is induced by a scheme isomorphism. -/
theorem contact_slice_representation {Q : StackInGroupoids.{0}} (B : StackFiniteLocallyFreeModule Q)
    (x : Q.toSchPseudofunctor.CoGrothendieck) (U : x.base.Modules)
    (j : (PresheafOfModules.pushforward₀ (Over.forget x) _).obj B.carrier.val ≅
        (PresheafOfModules.pushforward₀ (Over.post
          (Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor) (X := x)) _).obj U.bigPresheaf) :
    ∃ e : (B.pullback x).obj ≅ U, ∀ {z : Q.toSchPseudofunctor.CoGrothendieck} (b : z ⟶ x),
      j.hom.app (op (Over.mk b)) = (B.pullbackIso x).hom.app (op (Over.mk b)) ≫
        ((Scheme.Modules.pullback b.base).map e.hom).val.app (op ⊤) := by
  have reflectIso {C D : Type 1} [Category.{0} C] [Category.{0} D]
      (G : C ⥤ D) [G.IsEquivalence] {R : Dᵒᵖ ⥤ RingCat.{0}}
      (U V : PresheafOfModules.{0} R)
      (i : (PresheafOfModules.pushforward₀ G R).obj U ≅
        (PresheafOfModules.pushforward₀ G R).obj V) : ∃ e : U ≅ V, (PresheafOfModules.pushforward₀ G R).map e.hom = i.hom := by
    have : G.IsCoverDense ⊥ := ⟨fun d => by
      let a := G.objObjPreimageIso d
      have ht : Sieve.coverByImage G d = ⊤ :=
        Sieve.id_mem_iff_eq_top.mp ⟨⟨G.objPreimage d, a.inv, a.hom, a.inv_hom_id⟩⟩
      rw [ht]
      exact GrothendieckTopology.top_mem _ _⟩
    let H := PresheafOfModules.pushforward₀ G R
    have bij (U V : PresheafOfModules.{0} R) :
        Function.Bijective (fun f : U ⟶ V => H.map f) :=
      Stacks.PresheafOfModules.bijective_pushforward₀_map (G := G)
        (Presheaf.isSheaf_bot V.presheaf)
    obtain ⟨f, hf⟩ := (bij U V).surjective i.hom
    obtain ⟨g, hg⟩ := (bij V U).surjective i.inv
    change H.map f = i.hom at hf
    change H.map g = i.inv at hg
    refine ⟨⟨f, g, (bij U U).injective ?_, (bij V V).injective ?_⟩, hf⟩
    · rw [H.map_comp, hf, hg, i.hom_inv_id, H.map_id]
    · rw [H.map_comp, hf, hg, i.inv_hom_id, H.map_id]
  let G := Over.post (Pseudofunctor.CoGrothendieck.forget Q.toSchPseudofunctor) (X := x)
  have : G.IsEquivalence := totalCategory_overPost_isEquivalence Q x
  obtain ⟨i, hi⟩ := reflectIso G (B.pullback x).obj.bigPresheaf U.bigPresheaf
    ((B.pullbackIso x).symm ≪≫ j)
  let H := Scheme.bigPresheafFunctorFullyFaithful x.base
  let e := H.preimageIso (X := (B.pullback x).obj) (Y := U) i
  have he : (Scheme.bigPresheafFunctor x.base).map e.hom = i.hom := H.map_preimage _
  have h : j.hom = (B.pullbackIso x).hom ≫
      (PresheafOfModules.pushforward₀ G _).map ((Scheme.bigPresheafFunctor x.base).map e.hom) := by
    rw [he, hi]
    exact ((B.pullbackIso x).hom_inv_id_assoc j.hom).symm
  refine ⟨e, ?_⟩
  intro z b
  exact congrArg (fun f => f.app (op (Over.mk b))) h

end HodgeAtoms
