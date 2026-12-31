module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.site_equivalence_is_stack
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.SheafDescentProperSurjectiveUnconditional
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.CategoryTheory.Sites.Over
import TauCeti.CategoryTheory.Sites.Descent.Over

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u u₁ v₁ u₂ v₂

set_option quotPrecheck false in
local notation "OverMap" g:arg => (Over.map g).op.toPseudofunctor

/-- Restriction of a stack on schemes over a base to schemes over a scheme mapping to it. -/
@[blueprint "slice_over_map_is_stack.base_change"]
private theorem sliceOverMap_isStack_of_isStack {T W : Scheme.{u}} (r : W ⟶ T)
    (P : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hStk : P.IsStack (Scheme.fppfTopology.over T)) :
    ((OverMap r).comp P).IsStack (Scheme.fppfTopology.over W) := by
  haveI : P.IsStack (Scheme.fppfTopology.over T) := hStk
  haveI : (P.over (Over.mk r)).IsStack
      ((Scheme.fppfTopology.over T).over (Over.mk r)) := inferInstance
  have hTop : (Over.mk r).iteratedSliceEquiv.symm.functor.inducedTopology
        ((Scheme.fppfTopology.over T).over (Over.mk r)) =
      Scheme.fppfTopology.over W := by
    ext Y S
    have hDense : (Over.mk r).iteratedSliceEquiv.inverse.IsDenseSubsite
        (Scheme.fppfTopology.over (Over.mk r).left)
        ((Scheme.fppfTopology.over T).over (Over.mk r)) :=
      CategoryTheory.instIsDenseSubsiteOverLeftOverInverseIteratedSliceEquiv (Over.mk r)
    haveI : (Over.mk r).iteratedSliceEquiv.symm.functor.IsDenseSubsite
        (Scheme.fppfTopology.over W)
        ((Scheme.fppfTopology.over T).over (Over.mk r)) := hDense
    haveI : (Over.mk r).iteratedSliceEquiv.symm.functor.IsCoverDense
        ((Scheme.fppfTopology.over T).over (Over.mk r)) :=
      Functor.IsDenseSubsite.isCoverDense (Scheme.fppfTopology.over W) _ _
    haveI : (Over.mk r).iteratedSliceEquiv.symm.functor.IsLocallyFull
        ((Scheme.fppfTopology.over T).over (Over.mk r)) :=
      Functor.IsDenseSubsite.isLocallyFull (Scheme.fppfTopology.over W) _ _
    haveI : (Over.mk r).iteratedSliceEquiv.symm.functor.IsLocallyFaithful
        ((Scheme.fppfTopology.over T).over (Over.mk r)) :=
      Functor.IsDenseSubsite.isLocallyFaithful (Scheme.fppfTopology.over W) _ _
    rw [Functor.mem_inducedTopology_iff_of_isCoverDense]
    exact (Functor.functorPushforward_mem_iff (Scheme.fppfTopology.over W)
      ((Scheme.fppfTopology.over T).over (Over.mk r))
      (Over.mk r).iteratedSliceEquiv.symm.functor)
  have h := HodgeAtoms.Stack.isStack_of_siteEquivalence
    (Over.mk r).iteratedSliceEquiv.symm hTop (P.over (Over.mk r))
  have hEq : ((OverMap r).comp P) =
      (Over.mk r).iteratedSliceEquiv.symm.functor.op.toPseudofunctor.comp
        (P.over (Over.mk r)) := by
    have hAssoc : (Over.mk r).iteratedSliceEquiv.symm.functor.op.toPseudofunctor.comp
          ((Over.forget (Over.mk r)).op.toPseudofunctor.comp P) =
        (((Over.mk r).iteratedSliceEquiv.symm.functor.op ⋙
          (Over.forget (Over.mk r)).op).toPseudofunctor.comp P) := by
      simp only [Pseudofunctor.comp, PrelaxFunctor.comp]
      congr 1
      · funext x
        exact (Pseudofunctor.toPseudofunctor_comp_comp_mapId _ _ _ _).symm
      · funext x y z f h
        exact (Pseudofunctor.toPseudofunctor_comp_comp_mapComp _ _ _ _ _).symm
    have hComp : ((Over.mk r).iteratedSliceEquiv.symm.functor.op ⋙
          (Over.forget (Over.mk r)).op) = (Over.map r).op := rfl
    rw [hComp] at hAssoc
    exact hAssoc.symm
  rw [hEq]
  exact h

/-- Reindexing commutes with shrinking the fibres, as far as stackhood is concerned. -/
@[blueprint "slice_over_map_is_stack.shrink_comp"]
private theorem shrinkHoms_comp_isStack_of_isStack
    {C : Type _} {D : Type _} [Category.{_} C] [Category.{_} D] (r : C ⥤ D)
    (F : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{_, _})
    [∀ U, LocallySmall.{_} (F.obj U)]
    (J : GrothendieckTopology C)
    (hStk : ((r.op.toPseudofunctor).comp (Pseudofunctor.shrinkHoms F)).IsStack J) :
    letI : ∀ U : LocallyDiscrete Cᵒᵖ,
      LocallySmall.{_} (((r.op.toPseudofunctor).comp F).obj U) :=
        fun U => inferInstanceAs
          (LocallySmall.{w} (F.obj ⟨op (r.obj U.as.unop)⟩))
    (Pseudofunctor.shrinkHoms ((r.op.toPseudofunctor).comp F)).IsStack J := by
  letI : ∀ U : LocallyDiscrete Cᵒᵖ,
      LocallySmall.{w} (((r.op.toPseudofunctor).comp F).obj U) :=
    fun U => inferInstanceAs
      (LocallySmall.{w} (F.obj ⟨op (r.obj U.as.unop)⟩))
  have hmapId : ∀ (a : LocallyDiscrete Cᵒᵖ),
      ((r.op.toPseudofunctor).comp (Pseudofunctor.shrinkHoms F)).mapId a =
        (Pseudofunctor.shrinkHoms ((r.op.toPseudofunctor).comp F)).mapId a := by
    intro a
    have hΦid : ∀ (b : LocallyDiscrete Dᵒᵖ) (X : (Pseudofunctor.shrinkHoms F).obj b),
        ((Pseudofunctor.shrinkHoms F).mapId b).hom.toNatTrans.app X =
          (ShrinkHoms.functor (↑(F.obj b))).map (((F.mapId b).hom).toNatTrans.app X) :=
      fun b X => rfl
    have hΨid : ∀ (a : LocallyDiscrete Cᵒᵖ)
        (X : (Pseudofunctor.shrinkHoms ((r.op.toPseudofunctor).comp F)).obj a),
        ((Pseudofunctor.shrinkHoms ((r.op.toPseudofunctor).comp F)).mapId a).hom.toNatTrans.app X =
          (ShrinkHoms.functor (↑(((r.op.toPseudofunctor).comp F).obj a))).map
            ((((r.op.toPseudofunctor).comp F).mapId a).hom.toNatTrans.app X) :=
      fun a X => rfl
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext X
    apply (ShrinkHoms.inverse.{w} (((r.op.toPseudofunctor).comp F).obj a)).map_injective
    erw [Pseudofunctor.comp_mapId, Iso.trans_hom, Cat.Hom₂.comp_app,
      Functor.toPseudofunctor_mapId, PrelaxFunctor.map₂Iso_eqToIso, eqToIso.hom,
      Cat.eqToHom_app, hΦid, hΨid, Pseudofunctor.comp_mapId, Iso.trans_hom, Cat.Hom₂.comp_app,
      Functor.toPseudofunctor_mapId, PrelaxFunctor.map₂Iso_eqToIso, eqToIso.hom,
      Cat.eqToHom_app, Functor.map_comp, eqToHom_map, shrinkHoms_inverse_map_functor_map]
    erw [shrinkHoms_inverse_map_functor_map]
    rfl
  have hmapComp : ∀ {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c),
      ((r.op.toPseudofunctor).comp (Pseudofunctor.shrinkHoms F)).mapComp f g =
        (Pseudofunctor.shrinkHoms ((r.op.toPseudofunctor).comp F)).mapComp f g := by
    intro a b c f g
    have hΦcomp : ∀ {b₀ b₁ b₂ : LocallyDiscrete Dᵒᵖ} (f : b₀ ⟶ b₁) (g : b₁ ⟶ b₂)
        (X : (Pseudofunctor.shrinkHoms F).obj b₀),
        ((Pseudofunctor.shrinkHoms F).mapComp f g).hom.toNatTrans.app X =
          (ShrinkHoms.functor (↑(F.obj b₂))).map (((F.mapComp f g).hom).toNatTrans.app X) :=
      fun f g X => rfl
    have hΨcomp : ∀ {a b c : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
        (X : (Pseudofunctor.shrinkHoms ((r.op.toPseudofunctor).comp F)).obj a),
        ((Pseudofunctor.shrinkHoms ((r.op.toPseudofunctor).comp F)).mapComp f g).hom.toNatTrans.app X =
          (ShrinkHoms.functor (↑(((r.op.toPseudofunctor).comp F).obj c))).map
            ((((r.op.toPseudofunctor).comp F).mapComp f g).hom.toNatTrans.app X) :=
      fun f g X => rfl
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext X
    apply (ShrinkHoms.inverse.{w} (((r.op.toPseudofunctor).comp F).obj c)).map_injective
    erw [Pseudofunctor.comp_mapComp, Iso.trans_hom, Cat.Hom₂.comp_app,
      Functor.toPseudofunctor_mapComp, PrelaxFunctor.map₂Iso_eqToIso, eqToIso.hom,
      Cat.eqToHom_app, hΦcomp, hΨcomp, Pseudofunctor.comp_mapComp, Iso.trans_hom,
      Cat.Hom₂.comp_app, Functor.toPseudofunctor_mapComp, PrelaxFunctor.map₂Iso_eqToIso,
      eqToIso.hom, Cat.eqToHom_app, Functor.map_comp, eqToHom_map,
      shrinkHoms_inverse_map_functor_map]
    erw [shrinkHoms_inverse_map_functor_map]
    rfl
  have hEq : ((r.op.toPseudofunctor).comp (Pseudofunctor.shrinkHoms F)) =
      (Pseudofunctor.shrinkHoms ((r.op.toPseudofunctor).comp F)) := by
    refine Stacks.CategoryTheory.Pseudofunctor.ext_of_locallyDiscrete _ _ (fun _ => rfl) ?_ ?_
    · intro a b f
      exact rfl
    · intro a b c f g
      rw [hmapComp f g]
      exact HEq.rfl
  show (Pseudofunctor.shrinkHoms ((r.op.toPseudofunctor).comp F)).IsStack J
  rw [← hEq]
  exact hStk

/-- Pulling back a locally small fppf stack on schemes over `T` along a scheme
morphism `r : W ⟶ T` yields an fppf stack on schemes over `W`. -/
@[blueprint "slice_over_map_is_stack"]
theorem sliceOverMap_shrinkHoms_isStack {T W : Scheme.{u}} (r : W ⟶ T)
    (F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1})
    [∀ U, LocallySmall.{u} (F.obj U)]
    (hStk : (Pseudofunctor.shrinkHoms F).IsStack (Scheme.fppfTopology.over T)) :
    letI : ∀ U : LocallyDiscrete (Over W)ᵒᵖ, LocallySmall.{u} (((OverMap r).comp F).obj U) :=
      fun U => inferInstanceAs (LocallySmall.{u} (F.obj ⟨op ((Over.map r).obj U.as.unop)⟩))
    (Pseudofunctor.shrinkHoms ((OverMap r).comp F)).IsStack (Scheme.fppfTopology.over W) := by
  let G : LocallyDiscrete (Over W)ᵒᵖ ⥤ᵖ LocallyDiscrete (Over T)ᵒᵖ := OverMap r
  letI : ∀ U : LocallyDiscrete (Over W)ᵒᵖ, LocallySmall.{u} ((G.comp F).obj U) :=
    fun U => inferInstanceAs (LocallySmall.{u} (F.obj ⟨op ((Over.map r).obj U.as.unop)⟩))
  let P : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} := Pseudofunctor.shrinkHoms F
  have hPull : (G.comp P).IsStack (Scheme.fppfTopology.over W) :=
    HodgeAtoms.Stack.sliceOverMap_isStack_of_isStack r P hStk
  exact HodgeAtoms.Stack.shrinkHoms_comp_isStack_of_isStack
    (Over.map r) F (Scheme.fppfTopology.over W) hPull

end HodgeAtoms.Stack
