module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.chart_independence
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_cartesian_epi

/-!
# Pullback of a conormal surjection along a square
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- In a 2-Cartesian square of a closed immersion `i` and a morphism `g` which keeps smooth charts smooth,
with base change `j`, a conormal surjection of `i` pulls back to a conormal surjection of `j`. -/
theorem StackConormalSurjection.exists_pullback {F X P Z : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
    {j : StackInGroupoids.Hom P Z} {p : StackInGroupoids.Hom P F} {g : StackInGroupoids.Hom Z X}
    (hi : Stack.IsClosedImmersion i) (c : Cell(P, X; p.vcomp i, j.vcomp g))
    (hc : IsTwoCartesianWithCell i g p j c)
    (smooth : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z), IsRepresentableWith (HoldsViaSome @Smooth) t →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g))
    (N : StackFiniteLocallyFreeModule F) (Q : StackConormalSurjection i N) :
    ∃ Q' : StackConormalSurjection j (stackFiniteLocallyFree_pullback p N),
      ∀ (B : ClosedBaseChangeChart j) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (A : ClosedBaseChangeChart i) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
        (a : (Pseudofunctor.CoGrothendieck.map p).obj B.u ⟶ A.u)
        (b : (Pseudofunctor.CoGrothendieck.map g).obj (schemePointObject B.t) ⟶ schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map i).map a ≫ A.arrow =
          squareCellComponent p i j g c B.u ≫ (Pseudofunctor.CoGrothendieck.map g).map B.arrow ≫ b)
        (sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
          (show B.T ⟶ A.T from b.base) A.immersion),
        Q'.map B hB =
          (dualPullbackIsoOfIso (show B.u.base ⟶ A.u.base from a.base) (N.pullback A.u)
            ((stackFiniteLocallyFree_pullback p N).pullback B.u)
            (stackFiniteLocallyFree_trans N a)).inv ≫
          (Scheme.Modules.pullback (show B.u.base ⟶ A.u.base from a.base)).map (Q.map A hA) ≫
            conormalCartesianMap sq := by
  have hj : Stack.IsClosedImmersion j :=
    HodgeAtoms.isClosedImmersion_of_isTwoCartesianWithCell i g p j c hi hc
  have hsq : HodgeAtoms.Stack.IsTwoCartesian p j i g :=
    HodgeAtoms.Stack.isTwoCartesian_of_withCell hc
  have hpoint : ∀ {Y : StackInGroupoids.{u}} {T : Scheme.{u}}
      {t t' : StackInGroupoids.Hom (schemeStack T) Y}
      (n : schemePointObject t ⟶ schemePointObject t') (hn : n.base = 𝟙 _)
      (ht : IsRepresentableWith (HoldsViaSome @Smooth) t),
      IsRepresentableWith (HoldsViaSome @Smooth) t' := by
    intro Y T t t' n hn ht
    obtain ⟨n', hn', -⟩ := StackBigFlatSite.factor_over Y.toSchPseudofunctor Y.isGroupoid
      (𝟙 (schemePointObject t')) n (𝟙 _) ((congrArg (𝟙 _ ≫ ·) hn).trans (Category.id_comp _))
    obtain ⟨e⟩ := nonempty_iso_of_schemePointObject_arrow t' t n' (𝟙 T) hn'
    exact isRepresentableWith_of_iso e
      (compositionRepresentableEtaleSmooth _ _ (schemeStackMap_representableEtale (𝟙 T)) ht)
  have hp : ∀ (B : ClosedBaseChangeChart j)
      (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
      (t : StackInGroupoids.Hom (schemeStack B.T) Z)
      (m : schemePointObject B.t ⟶ schemePointObject t), m.base = 𝟙 _ →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g) :=
    fun B hB t m hm => smooth B.T t (hpoint m hm hB)
  have hex : ∀ (B : ClosedBaseChangeChart j)
      (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t),
      ∃ Qmap : (N.pullback ((Pseudofunctor.CoGrothendieck.map p).obj B.u)).dual.obj ⟶
          B.immersion.conormal.obj,
        ∀ (A : ClosedBaseChangeChart i) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
          (a : (Pseudofunctor.CoGrothendieck.map p).obj B.u ⟶ A.u)
          (b : (Pseudofunctor.CoGrothendieck.map g).obj (schemePointObject B.t) ⟶
            schemePointObject A.t)
          (_ : (Pseudofunctor.CoGrothendieck.map i).map a ≫ A.arrow =
            squareCellComponent p i j g c B.u ≫
              (Pseudofunctor.CoGrothendieck.map g).map B.arrow ≫ b)
          (sq : IsPullback B.immersion
            (show B.u.base ⟶ A.u.base from a.base) (show B.T ⟶ A.T from b.base) A.immersion),
          (dualPullbackIsoOfIso a.base (N.pullback A.u)
              (N.pullback ((Pseudofunctor.CoGrothendieck.map p).obj B.u))
              (stackFiniteLocallyFree_trans N a)).inv ≫
            (Scheme.Modules.pullback a.base).map (Q.map A hA) ≫
              conormalCartesianMap sq = Qmap := by
    intro B hB
    haveI : AlgebraicGeometry.IsClosedImmersion
        (show B.u.base ⟶ (schemePointObject B.t).base from B.arrow.base) := B.closed
    exact HodgeAtoms.Stack.StackConormalSurjection.exists_eq_pullback_of_square
      Q c hsq hj B.arrow B.cartesian (hp B hB)
  choose mapFun hmapFun using hex
  refine ⟨⟨mapFun, ?_, ?_⟩, ?_⟩
  · intro B hB
    haveI : AlgebraicGeometry.IsClosedImmersion
        (show B.u.base ⟶ (schemePointObject B.t).base from B.arrow.base) := B.closed
    obtain ⟨A₀, hA₀, a₀, a₀', b₀, b₀', haa', hbb', hb'b, ha'a, hab⟩ :=
      HodgeAtoms.Stack.exists_closedBaseChangeChart_of_square c hsq hj B.arrow B.cartesian
        (hp B hB)
    have sq₀ : IsPullback B.immersion
        (show B.u.base ⟶ A₀.u.base from a₀.base) (show B.T ⟶ A₀.T from b₀.base)
        A₀.immersion := by
      have ha : IsIso a₀.base :=
        ⟨a₀'.base, congrArg (fun k => k.base) haa', congrArg (fun k => k.base) ha'a⟩
      have hb : IsIso b₀.base :=
        ⟨b₀'.base, congrArg (fun k => k.base) hbb', congrArg (fun k => k.base) hb'b⟩
      have hcb : (show B.u.base ⟶ (schemePointObject B.t).base from B.arrow.base) ≫ b₀.base =
          a₀.base ≫ A₀.immersion := by
        have h : a₀.base ≫ A₀.arrow.base =
            (squareCellComponent p i j g c B.u).base ≫ B.arrow.base ≫ b₀.base :=
          congrArg (fun k => k.base) hab
        rw [squareCellComponent_base] at h
        exact (h.trans (Category.id_comp _)).symm
      exact IsPullback.of_vert_isIso ⟨hcb⟩
    have key := hmapFun B hB A₀ hA₀ a₀ b₀ hab sq₀
    rw [← key]
    haveI : Epi (Q.map A₀ hA₀) := Q.epi A₀ hA₀
    haveI : Epi ((Scheme.Modules.pullback a₀.base).map (Q.map A₀ hA₀)) :=
      schemeModulesPullback_map_epi _ _
    haveI : Epi (conormalCartesianMap sq₀) := conormalCartesianMap_epi sq₀
    exact epi_comp' (IsIso.epi_of_iso _) (epi_comp' inferInstance inferInstance)
  · intro B₁ B₂ hB₁ hB₂ α β hcomm sq
    haveI : AlgebraicGeometry.IsClosedImmersion
        (show B₂.u.base ⟶ (schemePointObject B₂.t).base from B₂.arrow.base) := B₂.closed
    obtain ⟨A₂, hA₂, a₂, a₂', b₂, b₂', haa', hbb', hb'b, ha'a, hab⟩ :=
      HodgeAtoms.Stack.exists_closedBaseChangeChart_of_square c hsq hj B₂.arrow B₂.cartesian
        (hp B₂ hB₂)
    have sq₂ : IsPullback B₂.immersion
        (show B₂.u.base ⟶ A₂.u.base from a₂.base) (show B₂.T ⟶ A₂.T from b₂.base)
        A₂.immersion := by
      have ha : IsIso a₂.base :=
        ⟨a₂'.base, congrArg (fun k => k.base) haa', congrArg (fun k => k.base) ha'a⟩
      have hb : IsIso b₂.base :=
        ⟨b₂'.base, congrArg (fun k => k.base) hbb', congrArg (fun k => k.base) hb'b⟩
      have hcb : (show B₂.u.base ⟶ (schemePointObject B₂.t).base from B₂.arrow.base) ≫ b₂.base =
          a₂.base ≫ A₂.immersion := by
        have h : a₂.base ≫ A₂.arrow.base =
            (squareCellComponent p i j g c B₂.u).base ≫ B₂.arrow.base ≫ b₂.base :=
          congrArg (fun k => k.base) hab
        rw [squareCellComponent_base] at h
        exact (h.trans (Category.id_comp _)).symm
      exact IsPullback.of_vert_isIso ⟨hcb⟩
    have hcomm' : (Pseudofunctor.CoGrothendieck.map i).map
          ((Pseudofunctor.CoGrothendieck.map p).map α ≫ a₂) ≫ A₂.arrow =
        squareCellComponent p i j g c B₁.u ≫
          (Pseudofunctor.CoGrothendieck.map g).map B₁.arrow ≫
            ((Pseudofunctor.CoGrothendieck.map g).map β ≫ b₂) := by
      have hn := HodgeAtoms.Stack.squareCellComponent_naturality p i j g c α
      have step : (Pseudofunctor.CoGrothendieck.map g).map ((Pseudofunctor.CoGrothendieck.map j).map α) ≫
            ((Pseudofunctor.CoGrothendieck.map g).map B₂.arrow ≫ b₂) =
          (Pseudofunctor.CoGrothendieck.map g).map B₁.arrow ≫
            ((Pseudofunctor.CoGrothendieck.map g).map β ≫ b₂) := by
        rw [← Category.assoc ((Pseudofunctor.CoGrothendieck.map g).map
              ((Pseudofunctor.CoGrothendieck.map j).map α))
            ((Pseudofunctor.CoGrothendieck.map g).map B₂.arrow) b₂,
          ← Functor.map_comp, hcomm, Functor.map_comp, Category.assoc]
      calc (Pseudofunctor.CoGrothendieck.map i).map
              ((Pseudofunctor.CoGrothendieck.map p).map α ≫ a₂) ≫ A₂.arrow
          = (Pseudofunctor.CoGrothendieck.map i).map
                ((Pseudofunctor.CoGrothendieck.map p).map α) ≫
              ((Pseudofunctor.CoGrothendieck.map i).map a₂ ≫ A₂.arrow) := by
            rw [Functor.map_comp, Category.assoc]
        _ = (Pseudofunctor.CoGrothendieck.map i).map
                ((Pseudofunctor.CoGrothendieck.map p).map α) ≫
              (squareCellComponent p i j g c B₂.u ≫
                (Pseudofunctor.CoGrothendieck.map g).map B₂.arrow ≫ b₂) :=
            congrArg _ hab
        _ = squareCellComponent p i j g c B₁.u ≫
              (Pseudofunctor.CoGrothendieck.map g).map
                ((Pseudofunctor.CoGrothendieck.map j).map α) ≫
                (Pseudofunctor.CoGrothendieck.map g).map B₂.arrow ≫ b₂ := by
            rw [← Category.assoc ((Pseudofunctor.CoGrothendieck.map i).map
                  ((Pseudofunctor.CoGrothendieck.map p).map α))
                (squareCellComponent p i j g c B₂.u)
                (((Pseudofunctor.CoGrothendieck.map g).map B₂.arrow) ≫ b₂), hn,
              Category.assoc]
        _ = squareCellComponent p i j g c B₁.u ≫
              (Pseudofunctor.CoGrothendieck.map g).map B₁.arrow ≫
                ((Pseudofunctor.CoGrothendieck.map g).map β ≫ b₂) := by
            exact congrArg _ step
    have sq' : IsPullback B₁.immersion
        (show B₁.u.base ⟶ A₂.u.base from ((Pseudofunctor.CoGrothendieck.map p).map α ≫ a₂).base)
        (show B₁.T ⟶ A₂.T from ((Pseudofunctor.CoGrothendieck.map g).map β ≫ b₂).base)
        A₂.immersion := sq.paste_vert sq₂
    have h2 := hmapFun B₂ hB₂ A₂ hA₂ a₂ b₂ hab sq₂
    have h1 := hmapFun B₁ hB₁ A₂ hA₂ ((Pseudofunctor.CoGrothendieck.map p).map α ≫ a₂)
      ((Pseudofunctor.CoGrothendieck.map g).map β ≫ b₂) hcomm' sq'
    have key := HodgeAtoms.Stack.dual_to_conormal_pullback_comp N
      ((Pseudofunctor.CoGrothendieck.map p).map α) a₂ sq₂ sq
      ((Pseudofunctor.CoGrothendieck.map p).map α ≫ a₂) rfl rfl sq' (Q.map A₂ hA₂)
    rw [h2, h1] at key
    have hdual : dualPullbackIsoOfIso α.base
          ((stackFiniteLocallyFree_pullback p N).pullback B₂.u)
          ((stackFiniteLocallyFree_pullback p N).pullback B₁.u)
          (stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback p N) α) =
        dualPullbackIsoOfIso ((Pseudofunctor.CoGrothendieck.map p).map α).base
          (N.pullback ((Pseudofunctor.CoGrothendieck.map p).obj B₂.u))
          (N.pullback ((Pseudofunctor.CoGrothendieck.map p).obj B₁.u))
          (stackFiniteLocallyFree_trans N ((Pseudofunctor.CoGrothendieck.map p).map α)) :=
      congrArg (dualPullbackIsoOfIso α.base _ _)
        (stackFiniteLocallyFree_trans_pullback p N α)
    refine (cancel_epi (dualPullbackIsoOfIso
      ((Pseudofunctor.CoGrothendieck.map p).map α).base
      (N.pullback ((Pseudofunctor.CoGrothendieck.map p).obj B₂.u))
      (N.pullback ((Pseudofunctor.CoGrothendieck.map p).obj B₁.u))
      (stackFiniteLocallyFree_trans N
        ((Pseudofunctor.CoGrothendieck.map p).map α))).inv).1 ?_
    rw [hdual]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    exact (Category.assoc _ _ _).trans key
  · intro B hB A hA a b hcomm sq
    exact (hmapFun B hB A hA a b hcomm sq).symm

end HodgeAtoms
