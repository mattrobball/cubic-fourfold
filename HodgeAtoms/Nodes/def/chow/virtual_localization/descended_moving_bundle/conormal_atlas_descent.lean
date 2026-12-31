module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.affine_flat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.chart_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.smooth_cotangent_tor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_cartesian_epi
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_data
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_smooth
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_values
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_local_descent

/-!
# Descent of conormal surjections along a smooth atlas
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

theorem exists_conormal_atlas_value {F F' X X' : StackInGroupoids.{u}} {tF : StackInGroupoids.Hom F F'}
    {tX : StackInGroupoids.Hom X X'} {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom F' X'}
    (κ : Cell(F, X'; tF.vcomp f, i.vcomp tX))
    (N : StackFiniteLocallyFreeModule F')
    (Q₀ : StackConormalSurjection i (stackFiniteLocallyFree_pullback tF N))
    (invariant : ∀ (B A : ClosedBaseChangeChart i) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
        (a : (Pseudofunctor.CoGrothendieck.map tF).obj B.u ⟶ (Pseudofunctor.CoGrothendieck.map tF).obj A.u)
        (b : (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject B.t) ⟶
          (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject A.t))
        (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ squareCellComponent tF f i tX κ A.u ≫
            (Pseudofunctor.CoGrothendieck.map tX).map A.arrow =
          squareCellComponent tF f i tX κ B.u ≫ (Pseudofunctor.CoGrothendieck.map tX).map B.arrow ≫ b)
        (sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
          (show B.T ⟶ A.T from b.base) A.immersion),
        Q₀.map B hB =
          (dualPullbackIsoOfIso (show B.u.base ⟶ A.u.base from a.base)
            ((stackFiniteLocallyFree_pullback tF N).pullback A.u)
            ((stackFiniteLocallyFree_pullback tF N).pullback B.u)
            (stackFiniteLocallyFree_trans N a)).inv ≫
          (Scheme.Modules.pullback (show B.u.base ⟶ A.u.base from a.base)).map (Q₀.map A hA) ≫
            conormalCartesianMap sq)
    (A : ClosedBaseChangeChart f) (C : ClosedBaseChangeChart i)
    (hC : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
    (r : schemePointObject A.t ⟶ (CoGrothendieck.map tX).obj (schemePointObject C.t))
    (hr : IsIso (show A.T ⟶ C.T from r.base))
    (a : (CoGrothendieck.map tF).obj C.u ⟶ A.u)
    (b : (CoGrothendieck.map tX).obj (schemePointObject C.t) ⟶ schemePointObject A.t)
    (ea : (CoGrothendieck.map f).map a ≫ A.arrow =
      squareCellComponent tF f i tX κ C.u ≫ (CoGrothendieck.map tX).map C.arrow ≫ b)
    (hbr : b ≫ r = 𝟙 _) (ha : IsIso (show C.u.base ⟶ A.u.base from a.base)) :
      ∃ q : (N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj, Epi q ∧
      ∀ (B : ClosedBaseChangeChart i) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (a : (Pseudofunctor.CoGrothendieck.map tF).obj B.u ⟶ A.u)
        (b : (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject B.t) ⟶ schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow =
          squareCellComponent tF f i tX κ B.u ≫ (Pseudofunctor.CoGrothendieck.map tX).map B.arrow ≫ b)
        (sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
          (show B.T ⟶ A.T from b.base) A.immersion),
        Q₀.map B hB =
          (dualPullbackIsoOfIso (show B.u.base ⟶ A.u.base from a.base) (N.pullback A.u)
            ((stackFiniteLocallyFree_pullback tF N).pullback B.u)
            (stackFiniteLocallyFree_trans N a)).inv ≫
          (Scheme.Modules.pullback (show B.u.base ⟶ A.u.base from a.base)).map q ≫
            conormalCartesianMap sq := by
    obtain ⟨s, hs, hsa⟩ := StackBigFlatSite.factor_over F'.toSchPseudofunctor F'.isGroupoid
      (𝟙 _) a (inv (show C.u.base ⟶ A.u.base from a.base)) (IsIso.inv_hom_id _)
    have hs' : IsIso (show A.u.base ⟶ C.u.base from s.base) :=
      (congrArg IsIso (show (show A.u.base ⟶ C.u.base from s.base) =
        inv (show C.u.base ⟶ A.u.base from a.base) from hs)).mpr inferInstance
    have es : (CoGrothendieck.map f).map s ≫ squareCellComponent tF f i tX κ C.u ≫
        (CoGrothendieck.map tX).map C.arrow = A.arrow ≫ r := by
      have h := congrArg (fun k => (CoGrothendieck.map f).map s ≫ k ≫ r) ea
      rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, hsa, (CoGrothendieck.map f).map_id,
        Category.id_comp, Category.assoc _ _ r, Category.assoc _ b r, hbr, Category.comp_id] at h
      exact h.symm
    have sr : IsPullback A.immersion (show A.u.base ⟶ C.u.base from s.base)
        (show A.T ⟶ C.T from r.base) C.immersion := by
      have hh : s.base ≫ (squareCellComponent tF f i tX κ C.u).base ≫ C.arrow.base =
          A.arrow.base ≫ r.base := congrArg (fun k => k.base) es
      rw [squareCellComponent_base] at hh
      have hh' : (show A.u.base ⟶ C.u.base from s.base) ≫ 𝟙 C.u.base ≫ C.immersion =
          A.immersion ≫ (show A.T ⟶ C.T from r.base) := hh
      rw [Category.id_comp] at hh'
      exact IsPullback.of_vert_isIso ⟨hh'.symm⟩
    refine ⟨(dualPullbackIsoOfIso (show A.u.base ⟶ C.u.base from s.base)
        ((stackFiniteLocallyFree_pullback tF N).pullback C.u) (N.pullback A.u)
        (stackFiniteLocallyFree_trans N s)).inv ≫
      (Scheme.Modules.pullback (show A.u.base ⟶ C.u.base from s.base)).map (Q₀.map C hC) ≫
        conormalCartesianMap sr, ?_, ?_⟩
    · have : Epi (Q₀.map C hC) := Q₀.epi C hC
      have : Epi (conormalCartesianMap sr) := conormalCartesianMap_epi sr
      infer_instance
    intro B hB u v eu su
    have ev : (CoGrothendieck.map f).map (u ≫ s) ≫ squareCellComponent tF f i tX κ C.u ≫
        (CoGrothendieck.map tX).map C.arrow =
        squareCellComponent tF f i tX κ B.u ≫ (CoGrothendieck.map tX).map B.arrow ≫ v ≫ r := by
      rw [Functor.map_comp, Category.assoc, es, ← Category.assoc, eu, Category.assoc, Category.assoc]
    have sv : IsPullback B.immersion (show B.u.base ⟶ C.u.base from (u ≫ s).base)
        (show B.T ⟶ C.T from (v ≫ r).base) C.immersion := su.paste_vert sr
    exact (invariant B C hB hC (u ≫ s) (v ≫ r) ev sv).trans
      (dual_to_conormal_pullback_comp N (i := C.immersion) (i' := A.immersion)
        (i'' := B.immersion) u s sr su (u ≫ s) rfl
        (show (show B.T ⟶ C.T from (v ≫ r).base) = v.base ≫ r.base from rfl)
        sv (Q₀.map C hC)).symm

/-- Let `i` be the base change of a closed immersion `f` along `tX`, and suppose that every map from a
scheme to the target of `tX` lifts to a smooth map to `X` after a smooth surjective base change. A
conormal surjection of `i` which is natural for the arrows of charts of `f` descends to a conormal
surjection of `f`. -/
theorem exists_descended_stackConormalSurjection {F F' X X' : StackInGroupoids.{u}} {tF : StackInGroupoids.Hom F F'}
    {tX : StackInGroupoids.Hom X X'} {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom F' X'}
    (hf : Stack.IsClosedImmersion f) (κ : Cell(F, X'; tF.vcomp f, i.vcomp tX)) (hκ : IsTwoCartesianWithCell f tX tF i κ)
    (lift : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X'), IsRepresentableWith (HoldsViaSome @Smooth) t →
      ∃ (T₁ : Scheme.{u}) (t₁ : StackInGroupoids.Hom (schemeStack T₁) X)
        (b : (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject t₁) ⟶ schemePointObject t),
        IsRepresentableWith (HoldsViaSome @Smooth) t₁ ∧ Smooth (show T₁ ⟶ T from b.base) ∧ Surjective (show T₁ ⟶ T from b.base))
    (smooth : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X), IsRepresentableWith (HoldsViaSome @Smooth) t →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp tX))
    (N : StackFiniteLocallyFreeModule F')
    (Q₀ : StackConormalSurjection i (stackFiniteLocallyFree_pullback tF N))
    (invariant : ∀ (B A : ClosedBaseChangeChart i) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
        (a : (Pseudofunctor.CoGrothendieck.map tF).obj B.u ⟶ (Pseudofunctor.CoGrothendieck.map tF).obj A.u)
        (b : (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject B.t) ⟶
          (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject A.t))
        (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ squareCellComponent tF f i tX κ A.u ≫
            (Pseudofunctor.CoGrothendieck.map tX).map A.arrow =
          squareCellComponent tF f i tX κ B.u ≫ (Pseudofunctor.CoGrothendieck.map tX).map B.arrow ≫ b)
        (sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
          (show B.T ⟶ A.T from b.base) A.immersion),
        Q₀.map B hB =
          (dualPullbackIsoOfIso (show B.u.base ⟶ A.u.base from a.base)
            ((stackFiniteLocallyFree_pullback tF N).pullback A.u)
            ((stackFiniteLocallyFree_pullback tF N).pullback B.u)
            (stackFiniteLocallyFree_trans N a)).inv ≫
          (Scheme.Modules.pullback (show B.u.base ⟶ A.u.base from a.base)).map (Q₀.map A hA) ≫
            conormalCartesianMap sq) :
    ∃ Q : StackConormalSurjection f N,
      ∀ (B : ClosedBaseChangeChart i) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (A : ClosedBaseChangeChart f) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
        (a : (Pseudofunctor.CoGrothendieck.map tF).obj B.u ⟶ A.u)
        (b : (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject B.t) ⟶ schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow =
          squareCellComponent tF f i tX κ B.u ≫ (Pseudofunctor.CoGrothendieck.map tX).map B.arrow ≫ b)
        (sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
          (show B.T ⟶ A.T from b.base) A.immersion),
        Q₀.map B hB =
          (dualPullbackIsoOfIso (show B.u.base ⟶ A.u.base from a.base) (N.pullback A.u)
            ((stackFiniteLocallyFree_pullback tF N).pullback B.u)
            (stackFiniteLocallyFree_trans N a)).inv ≫
          (Scheme.Modules.pullback (show B.u.base ⟶ A.u.base from a.base)).map (Q.map A hA) ≫
            conormalCartesianMap sq := by
  have hi := isClosedImmersion_of_isTwoCartesianWithCell f tX tF i κ hf hκ
  let good := fun A : ClosedBaseChangeChart f =>
    IsRepresentableWith (HoldsViaSome @Smooth) A.t ∧
    ∃ (C : ClosedBaseChangeChart i) (_ : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
      (r : schemePointObject A.t ⟶ (CoGrothendieck.map tX).obj (schemePointObject C.t)),
      IsIso (show A.T ⟶ C.T from r.base)
  have forward : ∀ (A : ClosedBaseChangeChart f) (C : ClosedBaseChangeChart i)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
      (r : schemePointObject A.t ⟶ (CoGrothendieck.map tX).obj (schemePointObject C.t)),
      IsIso (show A.T ⟶ C.T from r.base) →
      ∃ (a : (CoGrothendieck.map tF).obj C.u ⟶ A.u)
        (b : (CoGrothendieck.map tX).obj (schemePointObject C.t) ⟶ schemePointObject A.t),
        (CoGrothendieck.map f).map a ≫ A.arrow =
          squareCellComponent tF f i tX κ C.u ≫ (CoGrothendieck.map tX).map C.arrow ≫ b ∧
        b ≫ r = 𝟙 _ ∧ IsIso (show C.T ⟶ A.T from b.base) ∧
        IsIso (show C.u.base ⟶ A.u.base from a.base) ∧
        IsPullback C.immersion (show C.u.base ⟶ A.u.base from a.base)
          (show C.T ⟶ A.T from b.base) A.immersion := by
    intro A C hC r hr
    obtain ⟨b, hb, hbr⟩ := StackBigFlatSite.factor_over X'.toSchPseudofunctor X'.isGroupoid
      (𝟙 _) r (inv (show A.T ⟶ C.T from r.base)) (IsIso.inv_hom_id _)
    have hb' : IsIso (show C.T ⟶ A.T from b.base) :=
      (congrArg IsIso (show (show C.T ⟶ A.T from b.base) = inv (show A.T ⟶ C.T from r.base)
        from hb)).mpr inferInstance
    obtain ⟨a, ea, _⟩ := (terminal_arrow_iff A.arrow).mp A.cartesian
      ((CoGrothendieck.map tF).obj C.u)
      (squareCellComponent tF f i tX κ C.u ≫ (CoGrothendieck.map tX).map C.arrow ≫ b)
    have sq := isPullback_of_square_arrows hi κ hκ smooth C hC A a b ea
    refine ⟨a, b, ea, hbr, hb', ?_, sq⟩
    rw [← sq.isoPullback_hom_snd]
    infer_instance
  have hex : ∀ A : ClosedBaseChangeChart f, good A →
      ∃ q : (N.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj, Epi q ∧
      ∀ (B : ClosedBaseChangeChart i) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (a : (Pseudofunctor.CoGrothendieck.map tF).obj B.u ⟶ A.u)
        (b : (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject B.t) ⟶ schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow =
          squareCellComponent tF f i tX κ B.u ≫ (Pseudofunctor.CoGrothendieck.map tX).map B.arrow ≫ b)
        (sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
          (show B.T ⟶ A.T from b.base) A.immersion),
        Q₀.map B hB =
          (dualPullbackIsoOfIso (show B.u.base ⟶ A.u.base from a.base) (N.pullback A.u)
            ((stackFiniteLocallyFree_pullback tF N).pullback B.u)
            (stackFiniteLocallyFree_trans N a)).inv ≫
          (Scheme.Modules.pullback (show B.u.base ⟶ A.u.base from a.base)).map q ≫
            conormalCartesianMap sq := by
    rintro A ⟨_, C, hC, r, hr⟩
    obtain ⟨a, b, ea, hbr, hb, ha, sq⟩ := forward A C hC r hr
    exact exists_conormal_atlas_value κ N Q₀ invariant A C hC r hr a b ea hbr ha
  choose q hq using hex
  have key := exists_stackConormalSurjection_of_local hf N good (fun _ h => h.1)
    ?pull ?cover q (fun A hA => (hq A hA).1) ?nat
  case pull =>
    rintro B A ⟨hA, C, hC, r, hr⟩ b hb
    obtain ⟨isoB⟩ := nonempty_iso_of_schemePointObject_arrow B.t A.t b b.base rfl
    have : Smooth b.base := hb
    have hB := isRepresentableWith_of_iso isoB (compositionRepresentableSmooth _ _
      (schemeStackMap_representableSmooth b.base) hA)
    let l : B.T ⟶ C.T := (show B.T ⟶ A.T from b.base) ≫ (show A.T ⟶ C.T from r.base)
    have : Smooth l := by unfold l; infer_instance
    let t := (schemeStackMap l).vcomp C.t
    obtain ⟨u, c, hc, ht⟩ := exists_terminal_arrow_of_isClosedImmersion hi t
    obtain ⟨δ, hδ⟩ := exists_schemePointObject_arrow t (𝟙 X) l C.t
      ⟨Bicategory.rightUnitor (B := SchPseudofunctor.{u}) _⟩
    obtain ⟨w, hw, _⟩ := StackBigFlatSite.factor_over X'.toSchPseudofunctor X'.isGroupoid
      (b ≫ r) ((CoGrothendieck.map tX).map δ) (𝟙 B.T)
      ((congrArg (𝟙 B.T ≫ ·) hδ).trans (Category.id_comp l))
    refine ⟨hB, ⟨_, t, u, c, hc, ht⟩, compositionRepresentableSmooth _ _
      (schemeStackMap_representableSmooth l) hC, w, ?_⟩
    exact (congrArg IsIso (show (show B.T ⟶ B.T from w.base) = 𝟙 B.T from hw)).mpr inferInstance
  case cover =>
    intro A hA
    obtain ⟨T, t, b, ht, hb, hs⟩ := lift _ A.t hA
    obtain ⟨u, c, hc, hu⟩ := exists_terminal_arrow_of_isClosedImmersion hi t
    obtain ⟨v, d, hd, hv⟩ := exists_terminal_arrow_of_isClosedImmersion hf (t.vcomp tX)
    exact ⟨⟨_, _, v, d, hd, hv⟩, ⟨smooth T t ht, ⟨_, t, u, c, hc, hu⟩, ht,
      𝟙 _, inferInstanceAs (IsIso (𝟙 T))⟩, b, hb, hs⟩
  case nat =>
    intro B A hB hA a b ea sq
    obtain ⟨hsm, C, hC, r, hr⟩ := hB
    obtain ⟨u, v, eu, _, hv, hu, su⟩ := forward B C hC r hr
    have ev : (CoGrothendieck.map f).map (u ≫ a) ≫ A.arrow =
        squareCellComponent tF f i tX κ C.u ≫ (CoGrothendieck.map tX).map C.arrow ≫ v ≫ b := by
      rw [Functor.map_comp, Category.assoc, ea, ← Category.assoc, eu,
        Category.assoc, Category.assoc]
    have sv : IsPullback C.immersion (show C.u.base ⟶ A.u.base from (u ≫ a).base)
        (show C.T ⟶ A.T from (v ≫ b).base) A.immersion := su.paste_vert sq
    refine (cancel_epi (dualPullbackIsoOfIso a.base (N.pullback A.u) (N.pullback B.u)
      (stackFiniteLocallyFree_trans N a)).inv).mp ?_
    rw [Iso.inv_hom_id_assoc]
    refine conormal_pullback_injective N (i := B.immersion) (i' := C.immersion) u su ?_
    exact (dual_to_conormal_pullback_comp N (i := A.immersion) (i' := B.immersion)
        (i'' := C.immersion) u a sq su (u ≫ a) rfl
        (show (show C.T ⟶ A.T from (v ≫ b).base) = v.base ≫ b.base from rfl)
        sv (q A hA)).trans
      (((hq A hA).2 C hC (u ≫ a) (v ≫ b) ev sv).symm.trans
        ((hq B ⟨hsm, C, hC, r, hr⟩).2 C hC u v eu su))
  obtain ⟨Q, hQ⟩ := key
  refine ⟨Q, ?_⟩
  intro B hB A hA a b ea sq
  obtain ⟨u, c, hc, ht⟩ := exists_terminal_arrow_of_isClosedImmersion hf (B.t.vcomp tX)
  let D : ClosedBaseChangeChart f := ⟨_, _, u, c, hc, ht⟩
  have hD : good D := ⟨smooth _ _ hB, B, hB, 𝟙 _, inferInstanceAs (IsIso (𝟙 B.T))⟩
  obtain ⟨d, ed, _⟩ := (terminal_arrow_iff D.arrow).mp D.cartesian
    ((CoGrothendieck.map tF).obj B.u)
    (squareCellComponent tF f i tX κ B.u ≫ (CoGrothendieck.map tX).map B.arrow ≫ 𝟙 _)
  have sd := isPullback_of_square_arrows hi κ hκ smooth B hB D d (𝟙 _) ed
  obtain ⟨k, ek, _⟩ := (terminal_arrow_iff A.arrow).mp A.cartesian D.u (D.arrow ≫ b)
  have sk := (isPullback_of_terminal_arrows A.arrow A.cartesian D.arrow D.cartesian
    b k ek.symm).flip
  have eq : a = d ≫ k := by
    obtain ⟨m, _, hm⟩ := (terminal_arrow_iff A.arrow).mp A.cartesian
      ((CoGrothendieck.map tF).obj B.u)
      (squareCellComponent tF f i tX κ B.u ≫ (CoGrothendieck.map tX).map B.arrow ≫ b)
    refine (hm a ea).trans (hm _ ?_).symm
    dsimp only
    rw [Functor.map_comp, Category.assoc, ek, ← Category.assoc, ed, Category.assoc,
      Category.assoc, Category.id_comp]
  have h := dual_to_conormal_pullback_comp N (i := A.immersion) (i' := D.immersion)
    (i'' := B.immersion) d k sk sd a eq (Category.id_comp (show B.T ⟶ A.T from b.base)).symm
      sq (Q.map A hA)
  have hnat := Q.naturality D A (smooth _ B.t hB) hA k b ek sk
  rw [hnat, Iso.inv_hom_id_assoc, hQ D hD] at h
  exact ((hq D hD).2 B hB d (𝟙 _) ed sd).trans h

end HodgeAtoms
