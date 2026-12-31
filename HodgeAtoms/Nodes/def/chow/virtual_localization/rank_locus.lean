module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.defs
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.exists
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.rank_eq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.construction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.algebraic
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.open_quotient
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.quotientClosedImmersion
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_immersion_composition_on_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The underlying map of the composite of equivariant closed immersions is a closed immersion. -/
@[blueprint "equivariant_closed_immersion_comp"]
theorem isClosedImmersion_coherentActionUnderlyingMap_comp
    {G F X : AffineEquivariantDMStack k r}
    (j : G.action.action ⟶ F.action.action) (i : F.action.action ⟶ X.action.action)
    (hj : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp G.stack G.action F.stack F.action j).left)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left) :
    IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp G.stack G.action X.stack X.action (j ≫ i)).left := by
  let J := (yonedaGrp.obj Tgrp).singleObjSection.toFunctor.toPseudofunctor
  let j' : G.stack.val ⟶ F.stack.val := G.action.restrict ▸ F.action.restrict ▸ J.whiskerLeft j
  let i' : F.stack.val ⟶ X.stack.val := F.action.restrict ▸ X.action.restrict ▸ J.whiskerLeft i
  let ji' : G.stack.val ⟶ X.stack.val :=
    G.action.restrict ▸ X.action.restrict ▸ J.whiskerLeft (j ≫ i)
  have hcomp : j' ≫ i' = ji' := by
    have aux : ∀ {A B C : LocallyDiscrete (Over (Spec (CommRingCat.of k)))ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
        (hA : J.comp G.action.action = A) (hB : J.comp F.action.action = B)
        (hC : J.comp X.action.action = C),
        (hA ▸ hB ▸ J.whiskerLeft j : A ⟶ B) ≫ (hB ▸ hC ▸ J.whiskerLeft i : B ⟶ C) =
          (hA ▸ hC ▸ J.whiskerLeft (j ≫ i) : A ⟶ C) := by
      rintro _ _ _ rfl rfl rfl
      rfl
    exact aux G.action.restrict F.action.restrict X.action.restrict
  let eSlice : Pseudofunctor.CoGrothendieck.map j' ⋙ Pseudofunctor.CoGrothendieck.map i' ≅
      Pseudofunctor.CoGrothendieck.map ji' :=
    (Pseudofunctor.CoGrothendieck.mapCompIso j' i').symm ≪≫
      eqToIso (congrArg Pseudofunctor.CoGrothendieck.map hcomp)
  have heSlice : ∀ x : G.stack.val.CoGrothendieck,
      (Pseudofunctor.CoGrothendieck.forget X.stack.val).map (eSlice.hom.app x) = 𝟙 x.base := by
    have aux : ∀ (m : G.stack.val ⟶ X.stack.val) (hm : j' ≫ i' = m)
        (x : G.stack.val.CoGrothendieck),
        (Pseudofunctor.CoGrothendieck.forget X.stack.val).map
          (((Pseudofunctor.CoGrothendieck.mapCompIso j' i').symm ≪≫
            eqToIso (congrArg Pseudofunctor.CoGrothendieck.map hm)).hom.app x) = 𝟙 x.base := by
      rintro _ rfl x
      simp only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id]
      rfl
    exact aux ji' hcomp
  let θ := StackOver.ofSliceMapComp
    G.stack.property.1 F.stack.property.1 X.stack.property.1
    G.stack.property.2 F.stack.property.2 X.stack.property.2
    j' i' ji' eSlice heSlice
  have hcompClosed : IsClosedImmersion
      (Pseudofunctor.StrongTrans.vcomp
        (coherentActionUnderlyingMap Tgrp G.stack G.action F.stack F.action j).left
        (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left) :=
    closedImmersionCompositionOnStacks _ _ hj hi
  exact isRepresentableWith_of_iso θ hcompClosed

/-- A conormal surjection `q'` of `f' : F' ⟶ X`, for the pullback of `N` along `j : F' ⟶ F`, is the
restriction of a conormal surjection `q` of `f : F ⟶ X` if `X` is an algebraic stack, `f` and `f'`
are closed immersions of stacks, and for some invertible modification from `j` followed by `f` to
`f'`, `q'` agrees with the pullback of `q` along the conormal map of every induced commuting square
of closed base-change charts over smooth scheme charts of `X`. -/
@[blueprint "stack_conormal_surjection_restriction"]
def StackConormalSurjection.IsRestriction {F' F X : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom F X} {f' : StackInGroupoids.Hom F' X}
    {N : StackFiniteLocallyFreeModule F} (j : StackInGroupoids.Hom F' F)
    (q' : StackConormalSurjection f' (stackFiniteLocallyFree_pullback j N))
    (q : StackConormalSurjection f N) : Prop :=
  IsAlgebraicStack X ∧ IsClosedImmersion f ∧ IsClosedImmersion f' ∧
  ∃ cell : (j ≫ f : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ f',
    ∀ (A' : ClosedBaseChangeChart f') (A : ClosedBaseChangeChart f)
      (hA' : IsRepresentableWith (HoldsViaSome @Smooth) A'.t)
      (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
      (a : (Pseudofunctor.CoGrothendieck.map j).obj A'.u ⟶ A.u)
      (b : schemePointObject A'.t ⟶ schemePointObject A.t)
      (hcomm : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow =
        ((Pseudofunctor.CoGrothendieck.mapCompIso j f).inv.app A'.u ≫
          (totalModificationComponent cell A'.u).hom) ≫ A'.arrow ≫ b),
      (Scheme.Modules.pullback (show A'.u.base ⟶ A.u.base from a.base)).map (q.map A hA) ≫
          @conormalSquareMap A.u.base A'.u.base A.T A'.T A.immersion A'.immersion
            a.base b.base A.closed A'.closed (by
              have hbase :
                  (show A'.u.base ⟶ A.u.base from a.base) ≫
                      (show A.u.base ⟶ A.T from A.arrow.base) =
                    (𝟙 A'.u.base ≫ 𝟙 A'.u.base) ≫
                      (show A'.u.base ⟶ A'.T from A'.arrow.base) ≫
                        (show A'.T ⟶ A.T from b.base) := by
                have h :=
                  congrArg
                    (fun φ => (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map φ)
                    hcomm
                simp only [Functor.map_comp] at h
                exact h
              rw [Category.id_comp, Category.id_comp] at hbase
              exact hbase.symm) =
        (dualPullbackIsoOfIso (show A'.u.base ⟶ A.u.base from a.base) (N.pullback A.u)
          ((stackFiniteLocallyFree_pullback j N).pullback A'.u)
          (stackFiniteLocallyFree_trans N a)).hom ≫ q'.map A' hA'

/-- Let `f` and `f'` be closed immersions into an algebraic stack `X`, let `j` be a representable
open immersion, and let `cell` be an invertible modification from `j` followed by `f` to `f'`. Then
a conormal surjection of `f` has a restriction along `j`. -/
theorem StackConormalSurjection.exists_isRestriction_of_isAlgebraicStack
    {F' F X : StackInGroupoids.{u}} {j : StackInGroupoids.Hom F' F}
    {f : StackInGroupoids.Hom F X} {f' : StackInGroupoids.Hom F' X}
    {N : StackFiniteLocallyFreeModule F} (q : StackConormalSurjection f N)
    (hX : IsAlgebraicStack X) (hf : IsClosedImmersion f) (hf' : IsClosedImmersion f')
    (hj : representableOpenImmersion _ _ j)
    (cell : Nonempty ((j ≫ f : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ f')) :
    ∃ q' : StackConormalSurjection f' (stackFiniteLocallyFree_pullback j N),
      q'.IsRestriction j q := by
  obtain ⟨cell⟩ := cell
  obtain ⟨q', hq'⟩ :=
    StackConormalSurjection.exists_isRestriction_of_openImmersion q hf hf' hj cell
  exact ⟨q', hX, hf, hf', cell, hq'⟩

/-- The map of quotient stacks of a composite of equivariant maps is isomorphic to the composite of
the maps of quotient stacks. -/
theorem nonempty_equivariantQuotientMap_comp_iso {G F X : AffineEquivariantDMStack k r}
    (j : G.action.action ⟶ F.action.action) (i : F.action.action ⟶ X.action.action) :
    Nonempty ((equivariantQuotientMap G F j ≫ equivariantQuotientMap F X i :
      (stackActionQuotient Tgrp G.stack G.action).X.toSchPseudofunctor ⟶
        (stackActionQuotient Tgrp X.stack X.action).X.toSchPseudofunctor) ≅
      equivariantQuotientMap G X (j ≫ i)) :=
  stackActionQuotientMap_comp Tgrp G.stack F.stack X.stack G.action F.action X.action j i

/-- A conormal surjection restricts to the rank loci of its bundle. -/
@[blueprint "rank_locus_conormal_surjection_exists"]
theorem EquivariantRankLocus.exists_isRestriction {F X : AffineEquivariantDMStack k r}
    {i : F.action.action ⟶ X.action.action}
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) {s : ℕ}
    (L : EquivariantRankLocus F N s) :
    ∃ q' : StackConormalSurjection (equivariantQuotientMap L.locus X (L.inclusion ≫ i))
      (stackFiniteLocallyFree_pullback (equivariantQuotientMap L.locus F L.inclusion) N),
      q'.IsRestriction (equivariantQuotientMap L.locus F L.inclusion) q := by
  exact q.exists_isRestriction_of_isAlgebraicStack isAlgebraicStack_stackActionQuotient
    (isClosedImmersion_equivariantQuotientMap i hi)
    (isClosedImmersion_equivariantQuotientMap (L.inclusion ≫ i)
      (isClosedImmersion_coherentActionUnderlyingMap_comp L.inclusion i L.isClosed hi))
    (representableOpenImmersion_equivariantQuotientMap L.inclusion L.isOpen)
    (nonempty_equivariantQuotientMap_comp_iso L.inclusion i)

/-- A chosen restriction of the conormal surjection `q` to the rank locus `L`: the sealed choice
from `EquivariantRankLocus.exists_isRestriction`. -/
def EquivariantRankLocus.restriction {F X : AffineEquivariantDMStack k r}
    {i : F.action.action ⟶ X.action.action}
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) {s : ℕ}
    (L : EquivariantRankLocus F N s) :
    StackConormalSurjection (equivariantQuotientMap L.locus X (L.inclusion ≫ i))
      (stackFiniteLocallyFree_pullback (equivariantQuotientMap L.locus F L.inclusion) N) :=
  (L.exists_isRestriction hi q).choose

/-- The chosen restriction `EquivariantRankLocus.restriction` is a restriction of `q`. -/
theorem EquivariantRankLocus.restriction_isRestriction {F X : AffineEquivariantDMStack k r}
    {i : F.action.action ⟶ X.action.action}
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap Tgrp F.stack F.action X.stack X.action i).left)
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N) {s : ℕ}
    (L : EquivariantRankLocus F N s) :
    (L.restriction hi q).IsRestriction (equivariantQuotientMap L.locus F L.inclusion) q :=
  (L.exists_isRestriction hi q).choose_spec

end HodgeAtoms.Stack
