module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.finite_inertia_restriction
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_separated
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack_of_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.exists_vertical_iso_of_terminal
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_proj_is_hom_lift
import StacksFrontier.AlgebraicGeometry.Stacks.WellNighAffine
import StacksFrontier.AlgebraicGeometry.Stacks.WellNighAffineModuliTopology
import StacksFrontier.AlgebraicGeometry.Stacks.FiniteInertiaConsequences
import StacksFrontier.AlgebraicGeometry.Stacks.SeparationSourceOverBase
import StacksFrontier.AlgebraicGeometry.Stacks.SeparationBaseChange
import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicSpaceStackMapProperties
import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismRelative
import StacksFrontier.AlgebraicGeometry.Size.Cutoff
import StacksFrontier.SetTheory.Cardinal.StrongPrelimitCofinality
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteSchemeCoverChartSquares
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Cancellation
import StacksFrontier.AlgebraicGeometry.Spaces.Limits.QuasiAffineClosedInFinitePresentation
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Stacks.OpenSubschemeLocus
import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicSpaceStack
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteOverDenseOpenSubspace.ZeroPointNeighbourhoods
import StacksFrontier.AlgebraicGeometry.Spaces.FinitePresentationSliceGlueing.FppfMayerVietoris
import StacksFrontier.AlgebraicGeometry.Spaces.Bootstrap04S6Carriers
import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphism
import StacksFrontier.AlgebraicGeometry.Stacks.SeparatedDiagonalTFAE
import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.SeparatedAndClosed
import StacksFrontier.AlgebraicGeometry.Spaces.ProperSmallerBase
import StacksFrontier.CategoryTheory.TwoYoneda.TautologicalValue
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.UniversallyClosed
import StacksFrontier.AlgebraicGeometry.Stacks.ChowChangeOfBaseCarryBack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.separated_of_well_nigh_affine_stabilizer_pullback_diag

/-!
# Separatedness of a representable map from a well-nigh affine stack

Stacks Project, Lemma 106.13.8 (Tag 0DUE), proof, last step: the well-nigh affine stack `W`
is separated (Lemma 106.13.2, Tag 0DUM), the diagonal of `X` is separated because the inertia
of `X` is finite (Morphisms of Stacks, Lemma 101.6.1, Tag 0CL0), separatedness of `W ⟶ X`
follows from Morphisms of Stacks, Lemma 101.4.12 (Tag 050M), and that `f` is representable by
separated algebraic spaces then follows from Tag 04YS once `f` is representable by algebraic
spaces. Neither an etale hypothesis on `f` nor stabilizer-preservation is used (proposal
verdict 268013). The StacksFrontier theorems are stated for algebraic stacks over a big fppf
site, so the proof needs the transports to `AlgebraicStacks B S hS` recorded in the node's
sketch; no direct application to `StackInGroupoids` is claimed.
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

private theorem isWellNighAffine_of_scheme_bc
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} (hS : B.Contains S)
    {W_B : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u + 1} B S hS}
    (V_obj : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (hV_obj_aff : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V_obj))
    (f_v : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u + 1} B S hS V_obj ⟶ W_B)
    (hbc_fv : ∀ (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
        (y : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤ W_B.val.val.obj)
        (_hy : y ⋙ W_B.val.val.p = Over.map U.hom),
        ∃ (Z : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property),
          IsFinite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
            (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom (Category.comp_id _))) ∧
          Flat ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
            (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom (Category.comp_id _))) ∧
          LocallyOfFinitePresentation
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
              (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom (Category.comp_id _))) ∧
          Surjective ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
            (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom (Category.comp_id _))) ∧
          Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom)
              (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u + 1} B S hS V_obj).val.val.p
              W_B.val.val.p y f_v.hom.hom.toFunctor)
            (Stacks.CategoryTheory.presheafOfCategories (yoneda.obj Z ⋙ typeToCat)).p))
    (hrep_fv : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces B S hS f_v.hom.hom) :
    Stacks.AlgebraicGeometry.Stack.IsWellNighAffine.{u, u + 1} B S hS W_B := by
  -- Helper: convert an EquivalenceOver between presheafOfCategories into a presheaf Iso.
  have eqv_to_iso {U : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
      {F G : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u}
      (E : Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).p
        (Stacks.CategoryTheory.presheafOfCategories (G ⋙ typeToCat)).p) :
      F ≅ G := by
    have hhom_obj : ∀ {X : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property}
        (x : F.obj (op X)), (E.hom.functor.obj ⟨X, Discrete.mk x⟩).base = X :=
      fun x => Functor.congr_obj E.hom.w ⟨_, Discrete.mk x⟩
    have hinv_obj : ∀ {X : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property}
        (y : G.obj (op X)), (E.inv.functor.obj ⟨X, Discrete.mk y⟩).base = X :=
      fun y => Functor.congr_obj E.inv.w ⟨_, Discrete.mk y⟩
    let toG (X : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)
        (x : F.obj (op X)) : G.obj (op X) :=
      G.map (eqToHom (congrArg op (hhom_obj x)))
        (E.hom.functor.obj ⟨X, Discrete.mk x⟩).fiber.as
    let toF (X : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)
        (y : G.obj (op X)) : F.obj (op X) :=
      F.map (eqToHom (congrArg op (hinv_obj y)))
        (E.inv.functor.obj ⟨X, Discrete.mk y⟩).fiber.as
    have htoG_nat : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property}
        (g : X ⟶ Y) (y : F.obj (op Y)),
        toG X (F.map g.op y) = G.map g.op (toG Y y) := by
      intro X Y g y
      let k : (⟨X, Discrete.mk (F.map g.op y)⟩ :
          (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).obj) ⟶
        ⟨Y, Discrete.mk y⟩ := ⟨g, Discrete.eqToHom rfl⟩
      have hk_w : (E.hom.functor.map k).base =
          eqToHom (hhom_obj (F.map g.op y)) ≫ g ≫ eqToHom (hhom_obj y).symm :=
        Functor.congr_hom E.hom.w k
      have hfib := Discrete.eq_of_hom (E.hom.functor.map k).fiber
      dsimp [toG]
      have hstep := congrArg (G.map (eqToHom (congrArg op (hhom_obj (F.map g.op y))))) hfib
      calc G.map (eqToHom (congrArg op (hhom_obj (F.map g.op y))))
            (E.hom.functor.obj ⟨X, Discrete.mk (F.map g.op y)⟩).fiber.as
          = G.map (eqToHom (congrArg op (hhom_obj (F.map g.op y))))
              (G.map (E.hom.functor.map k).base.op (E.hom.functor.obj ⟨Y, Discrete.mk y⟩).fiber.as) := hstep
        _ = G.map ((E.hom.functor.map k).base.op ≫ eqToHom (congrArg op (hhom_obj (F.map g.op y))))
              (E.hom.functor.obj ⟨Y, Discrete.mk y⟩).fiber.as := by rw [Functor.map_comp]; rfl
        _ = G.map (eqToHom (congrArg op (hhom_obj y)) ≫ g.op)
              (E.hom.functor.obj ⟨Y, Discrete.mk y⟩).fiber.as := by
              congr 2; rw [hk_w]; simp
        _ = G.map g.op (G.map (eqToHom (congrArg op (hhom_obj y)))
              (E.hom.functor.obj ⟨Y, Discrete.mk y⟩).fiber.as) := by rw [Functor.map_comp]; rfl
    have htoF_nat : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property}
        (g : X ⟶ Y) (y : G.obj (op Y)),
        toF X (G.map g.op y) = F.map g.op (toF Y y) := by
      intro X Y g y
      let k : (⟨X, Discrete.mk (G.map g.op y)⟩ :
          (Stacks.CategoryTheory.presheafOfCategories (G ⋙ typeToCat)).obj) ⟶
        ⟨Y, Discrete.mk y⟩ := ⟨g, Discrete.eqToHom rfl⟩
      have hk_w : (E.inv.functor.map k).base =
          eqToHom (hinv_obj (G.map g.op y)) ≫ g ≫ eqToHom (hinv_obj y).symm :=
        Functor.congr_hom E.inv.w k
      have hfib := Discrete.eq_of_hom (E.inv.functor.map k).fiber
      dsimp [toF]
      have hstep := congrArg (F.map (eqToHom (congrArg op (hinv_obj (G.map g.op y))))) hfib
      calc F.map (eqToHom (congrArg op (hinv_obj (G.map g.op y))))
            (E.inv.functor.obj ⟨X, Discrete.mk (G.map g.op y)⟩).fiber.as
          = F.map (eqToHom (congrArg op (hinv_obj (G.map g.op y))))
              (F.map (E.inv.functor.map k).base.op (E.inv.functor.obj ⟨Y, Discrete.mk y⟩).fiber.as) := hstep
        _ = F.map ((E.inv.functor.map k).base.op ≫ eqToHom (congrArg op (hinv_obj (G.map g.op y))))
              (E.inv.functor.obj ⟨Y, Discrete.mk y⟩).fiber.as := by rw [Functor.map_comp]; rfl
        _ = F.map (eqToHom (congrArg op (hinv_obj y)) ≫ g.op)
              (E.inv.functor.obj ⟨Y, Discrete.mk y⟩).fiber.as := by
              congr 2; rw [hk_w]; simp
        _ = F.map g.op (F.map (eqToHom (congrArg op (hinv_obj y)))
              (E.inv.functor.obj ⟨Y, Discrete.mk y⟩).fiber.as) := by rw [Functor.map_comp]; rfl
    refine NatIso.ofComponents (fun X =>
      { hom := TypeCat.ofHom (toG X.unop)
        inv := TypeCat.ofHom (toF X.unop)
        hom_inv_id := by
          ext x
          let a : (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).obj :=
            ⟨X.unop, Discrete.mk x⟩
          let b := E.hom.functor.obj a
          have hbase : b.base = X.unop := hhom_obj x
          have hfib_u := Discrete.eq_of_hom (E.unitIso.hom.app a).fiber
          have hbase_u : (E.unitIso.hom.app a).base =
              eqToHom (show a.base = (E.inv.functor.obj b).base from
                ((Functor.congr_obj E.inv.w b).trans hbase).symm) := by
            have := congrArg (fun η => η.app a) E.unit_over
            simpa using this
          change F.map (eqToHom (congrArg op (hinv_obj (toG X.unop x))))
              (E.inv.functor.obj ⟨X.unop, Discrete.mk (toG X.unop x)⟩).fiber.as = x
          have htoG_eq : toG X.unop x = G.map (eqToHom hbase.symm).op b.fiber.as := by
            dsimp [toG]
            have h : eqToHom (congrArg op (hhom_obj x)) = (eqToHom hbase.symm).op := by simp
            rw [h]
          have hstep : toF X.unop (G.map (eqToHom hbase.symm).op b.fiber.as) =
              F.map (eqToHom hbase.symm).op (toF b.base b.fiber.as) :=
            htoF_nat (eqToHom hbase.symm) b.fiber.as
          calc toF X.unop (toG X.unop x)
              = toF X.unop (G.map (eqToHom hbase.symm).op b.fiber.as) := congrArg (toF X.unop) htoG_eq
            _ = F.map (eqToHom hbase.symm).op (toF b.base b.fiber.as) := hstep
            _ = F.map (eqToHom (congrArg op (hinv_obj b.fiber.as)) ≫ (eqToHom hbase.symm).op)
                  (E.inv.functor.obj b).fiber.as := by dsimp [toF]; rw [Functor.map_comp]; rfl
            _ = F.map (E.unitIso.hom.app a).base.op (E.inv.functor.obj b).fiber.as := by
                  have h : eqToHom (congrArg op (hinv_obj b.fiber.as)) ≫ (eqToHom hbase.symm).op =
                      (E.unitIso.hom.app a).base.op := by rw [hbase_u, eqToHom_op, eqToHom_op, eqToHom_trans]; rfl
                  exact congrArg (fun k => F.map k (E.inv.functor.obj b).fiber.as) h
            _ = x := hfib_u.symm
        inv_hom_id := by
          ext y
          let a : (Stacks.CategoryTheory.presheafOfCategories (G ⋙ typeToCat)).obj :=
            ⟨X.unop, Discrete.mk y⟩
          let b := E.inv.functor.obj a
          have hbase : b.base = X.unop := hinv_obj y
          have hfib_c := Discrete.eq_of_hom (E.counitIso.hom.app a).fiber
          have hbase_c : (E.counitIso.hom.app a).base =
              eqToHom (show (E.hom.functor.obj b).base = a.base from
                (Functor.congr_obj E.hom.w b).trans hbase) := by
            have := congrArg (fun η => η.app a) E.counit_over
            simpa using this
          change G.map (eqToHom (congrArg op (hhom_obj (toF X.unop y))))
              (E.hom.functor.obj ⟨X.unop, Discrete.mk (toF X.unop y)⟩).fiber.as = y
          have htoF_eq : toF X.unop y = F.map (eqToHom hbase.symm).op b.fiber.as := by
            dsimp [toF]
            have h : eqToHom (congrArg op (hinv_obj y)) = (eqToHom hbase.symm).op := by simp
            rw [h]
          have hstep : toG X.unop (F.map (eqToHom hbase.symm).op b.fiber.as) =
              G.map (eqToHom hbase.symm).op (toG b.base b.fiber.as) :=
            htoG_nat (eqToHom hbase.symm) b.fiber.as
          have hbase_eq_a : (E.hom.functor.obj b).base = X.unop :=
            (Functor.congr_obj E.hom.w b).trans hbase
          calc toG X.unop (toF X.unop y)
              = toG X.unop (F.map (eqToHom hbase.symm).op b.fiber.as) := congrArg (toG X.unop) htoF_eq
            _ = G.map (eqToHom hbase.symm).op (toG b.base b.fiber.as) := hstep
            _ = G.map (eqToHom (congrArg op (hhom_obj b.fiber.as)) ≫ (eqToHom hbase.symm).op)
                  (E.hom.functor.obj b).fiber.as := by dsimp [toG]; rw [Functor.map_comp]; rfl
            _ = G.map (eqToHom (congrArg op hbase_eq_a)) (E.hom.functor.obj b).fiber.as := by
                  have h : eqToHom (congrArg op (hhom_obj b.fiber.as)) ≫ (eqToHom hbase.symm).op =
                      eqToHom (congrArg op hbase_eq_a) := by rw [eqToHom_op, eqToHom_trans]; rfl
                  exact congrArg (fun k => G.map k (E.hom.functor.obj b).fiber.as) h
            _ = G.map (eqToHom (congrArg op hbase_eq_a)) (G.map (E.counitIso.hom.app a).base.op y) :=
                  congrArg (G.map (eqToHom (congrArg op hbase_eq_a))) hfib_c
            _ = G.map ((E.counitIso.hom.app a).base.op ≫ eqToHom (congrArg op hbase_eq_a)) y := by
                  rw [Functor.map_comp]; rfl
            _ = G.map (𝟙 (op X.unop)) y := by
                  have h : (E.counitIso.hom.app a).base.op ≫ eqToHom (congrArg op hbase_eq_a) =
                      𝟙 (op X.unop) := by rw [hbase_c, eqToHom_op, eqToHom_trans, eqToHom_refl]; rfl
                  rw [h]
            _ = y := by rw [G.map_id]; rfl })
      (fun {X Y} g => by
        ext x
        exact htoG_nat g.unop x)
  have reloc_arrow_iso : ∀ (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
      (F : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u)
      (hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property F)
      (Z : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)
      (e : F ≅ yoneda.obj Z),
      ∃ e₁ : ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
          ⟨F, hF⟩).obj.left ≅ yoneda.obj ((Over.map U.hom).obj Z),
        e₁.hom ≫ yoneda.map (Over.homMk Z.hom rfl : (Over.map U.hom).obj Z ⟶ Over.mk U.hom) =
          (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
            ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
              ⟨F, hF⟩)).hom := by
    intro U F hF Z e
    let i1 := (Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso B U.left.obj S U.left.property hS U.hom).app ⟨F, hF⟩
    let i2 := (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).mapIso e
    let i3 := (Stacks.CategoryTheory.OverShriek.relocalizeYonedaIso U.hom).app Z
    refine ⟨i1 ≪≫ i2 ≪≫ i3, ?_⟩
    simp only [Iso.trans_hom, Category.assoc]
    rw [Stacks.AlgebraicGeometry.Stack.relocalizeToYoneda_yoneda U.hom Z]
    dsimp only [i2, Functor.mapIso_hom]
    rw [Stacks.AlgebraicGeometry.relocalizeToYoneda_naturality B U.left.obj S U.left.property hS U.hom e.hom,
      ← Stacks.AlgebraicGeometry.Space.relocalizeToYoneda_eq B U.left.obj S U.left.property hS U.hom ⟨F, hF⟩]
    exact (Iso.hom_inv_id_assoc i1 _).symm ▸ rfl
  have exists_iso_of_bc : ∀ (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
      (y : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤ W_B.val.val.obj)
      (_hy : y ⋙ W_B.val.val.p = Over.map U.hom)
      (F : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u),
      Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom)
          (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u + 1} B S hS V_obj).val.val.p
          W_B.val.val.p y f_v.hom.hom.toFunctor)
        (Stacks.CategoryTheory.presheafOfCategories (F ⋙ typeToCat)).p) →
      ∃ (Z : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property),
        IsFinite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
          (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom (Category.comp_id _))) ∧
        Flat ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
          (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom (Category.comp_id _))) ∧
        LocallyOfFinitePresentation
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
            (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom (Category.comp_id _))) ∧
        Surjective ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
          (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom (Category.comp_id _))) ∧
        Nonempty (F ≅ yoneda.obj Z) := by
    intro U y hy F ⟨E⟩
    obtain ⟨Z, h1, h2, h3, h4, ⟨EZ⟩⟩ := hbc_fv U y hy
    exact ⟨Z, h1, h2, h3, h4, ⟨eqv_to_iso (E.symm.trans EZ)⟩⟩
  have hfv_fin : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsFinite B S hS f_v := by
    refine ⟨hrep_fv, ?_⟩
    intro U y hy F hF hE
    obtain ⟨Z, hZ_fin, _, _, _, ⟨e⟩⟩ := exists_iso_of_bc U y hy F hE
    obtain ⟨e₁, he₁⟩ := reloc_arrow_iso U F hF Z e
    have hmap_fin : Stacks.AlgebraicGeometry.Space.IsFinite B S hS
        (yoneda.map (Over.homMk Z.hom rfl : (Over.map U.hom).obj Z ⟶ Over.mk U.hom)) :=
      (Stacks.AlgebraicGeometry.Space.isFinite_yoneda_map_iff B S hS _).2 hZ_fin
    exact Stacks.AlgebraicGeometry.Space.isFinite_of_arrowIso B S hS
      (yoneda.map (Over.homMk Z.hom rfl : (Over.map U.hom).obj Z ⟶ Over.mk U.hom))
      _ e₁.symm (Iso.refl _) (by rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, ← he₁, Iso.inv_hom_id_assoc]) hmap_fin
  have hfv_fp : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsRelativelyFinitePresentation B S hS f_v := by
    refine ⟨hrep_fv, ?_⟩
    intro U y hy F hF hE
    obtain ⟨Z, hZ_fin, _, hZ_lfp, _, ⟨e⟩⟩ := exists_iso_of_bc U y hy F hE
    obtain ⟨e₁, he₁⟩ := reloc_arrow_iso U F hF Z e
    have hZ_fp_of : ∀ {A C : Scheme.{u}} (q : A ⟶ C),
        IsFinite q → LocallyOfFinitePresentation q → Stacks.AlgebraicGeometry.FinitePresentation q := by
      intro A C q hfin hlfp
      have := hfin
      exact ⟨hlfp, inferInstance, inferInstance⟩
    let m_Z : (Over.map U.hom).obj Z ⟶ Over.mk U.hom := Over.homMk Z.hom rfl
    have hZ_fp : Stacks.AlgebraicGeometry.FinitePresentation
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map m_Z) :=
      hZ_fp_of _ hZ_fin hZ_lfp
    have hmap_fp : Stacks.AlgebraicGeometry.Space.IsFinitePresentation B S hS (yoneda.map m_Z) :=
      Stacks.AlgebraicGeometry.Space.isFinitePresentation_yoneda_map B S hS m_Z hZ_fp
    let f_alg := (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
      ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
        ⟨F, hF⟩)).hom
    exact Stacks.AlgebraicGeometry.Space.isFinitePresentation_of_arrowIso B S hS (yoneda.map m_Z) f_alg
      e₁.inv (𝟙 _) (by rw [Category.comp_id]; exact (Iso.inv_comp_eq e₁).2 he₁.symm) hmap_fp
  have hfv_flat : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsFlat B S hS f_v := by
    rw [Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.isFlat_iff_hasPropertyOnSomeSmoothDiagram]
    have : (Stacks.AlgebraicGeometry.Stack.spaceProperty B S hS
        (fun _ _ h => Stacks.AlgebraicGeometry.Space.IsFlat B S hS h)).IsLocalAtTarget
        (Stacks.AlgebraicGeometry.Space.Topology.fppf.precoverage.{u, 0} B S hS) :=
      Stacks.AlgebraicGeometry.Space.isLocalAtTarget_fppf_flatProperty B S hS
    have hrel : Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, 0} B S hS
        (Stacks.AlgebraicGeometry.Stack.spaceProperty B S hS
          (fun _ _ h => Stacks.AlgebraicGeometry.Space.IsFlat B S hS h))
        f_v.hom hrep_fv := by
      intro U y hy F hF hE
      obtain ⟨Z, _, hZ_flat, _, _, ⟨e⟩⟩ := exists_iso_of_bc U y hy F hE
      obtain ⟨e₁, he₁⟩ := reloc_arrow_iso U F hF Z e
      have hmap_flat : Stacks.AlgebraicGeometry.Space.IsFlat B S hS
          (yoneda.map (Over.homMk Z.hom rfl : (Over.map U.hom).obj Z ⟶ Over.mk U.hom)) :=
        Stacks.AlgebraicGeometry.Space.isFlat_yoneda_map B S hS _ hZ_flat
      have hflatP : (Stacks.AlgebraicGeometry.Space.flatProperty B S hS).RespectsIso :=
        (Stacks.AlgebraicGeometry.Space.isLocalAtTarget_fppf_flatProperty B S hS).toRespects
      let A_F : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS :=
        ⟨((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
          ⟨F, hF⟩).obj.left,
         ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
          ⟨F, hF⟩).property⟩
      let A_Z : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS :=
        ⟨yoneda.obj ((Over.map U.hom).obj Z),
         Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS ((Over.map U.hom).obj Z)⟩
      let e₁_as : A_F ⟶ A_Z := ObjectProperty.homMk e₁.hom
      have he₁_iso : IsIso e₁_as :=
        ⟨ObjectProperty.homMk e₁.inv, ObjectProperty.hom_ext _ e₁.hom_inv_id, ObjectProperty.hom_ext _ e₁.inv_hom_id⟩
      let m_as : A_Z ⟶ ⟨yoneda.obj (Over.mk U.hom), Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS _⟩ :=
        ObjectProperty.homMk (yoneda.map (Over.homMk Z.hom rfl : (Over.map U.hom).obj Z ⟶ Over.mk U.hom))
      have hcomm : e₁_as ≫ m_as =
          Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
            ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
              ⟨F, hF⟩) :=
        ObjectProperty.hom_ext _ he₁
      change Stacks.AlgebraicGeometry.Space.flatProperty B S hS _
      rw [← hcomm]
      exact @MorphismProperty.RespectsLeft.precomp _ _ _ _ hflatP.toRespectsLeft _ _ _ e₁_as he₁_iso m_as hmap_flat
    exact @Stacks.AlgebraicGeometry.Stack.hasPropertyOnSomeSmoothDiagram_of_hasRelativeProperty.{u, u + 1, 0}
      B S hS (fun _ _ h => Stacks.AlgebraicGeometry.Space.IsFlat B S hS h) _
      (Stacks.AlgebraicGeometry.Space.isLocalAtTarget_fppf_flatProperty B S hS)
      _ _ W_B.property f_v.hom hrep_fv hrel
  have hfv_surj : Stacks.AlgebraicGeometry.Stack.IsSurjective B S hS f_v := by
    change Function.Surjective (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.pointsMap B S hS f_v)
    intro x
    induction x using Quotient.inductionOn with
    | h p =>
      let hpW := Classical.choose W_B.property
      let y_fun : Stacks.AlgebraicGeometry.BigFppfOver B p.base.left.obj p.base.left.property ⥤ W_B.val.val.obj :=
        Over.iteratedSliceBackward p.base ⋙
          Stacks.CategoryTheory.Functor.TwoYoneda.liftFunctor W_B.val.val.p hpW p.base ⟨p.obj, p.over⟩
      have hy_fun : y_fun ⋙ W_B.val.val.p = Over.map p.base.hom := by
        dsimp only [y_fun]
        rw [Functor.assoc]
        exact (congrArg (Over.iteratedSliceBackward p.base ⋙ ·)
          (Stacks.CategoryTheory.Functor.TwoYoneda.liftFunctor_w W_B.val.val.p hpW p.base ⟨p.obj, p.over⟩)).trans
          (CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => rfl))
      obtain ⟨Z, _, _, _, hZ_surj, ⟨EZ⟩⟩ := hbc_fv p.base y_fun hy_fun
      let pZ_sch := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B p.base.left.obj p.base.left.property).map
        (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom (Category.comp_id _))
      have hspec_ne : Nonempty (Spec (.of p.carrier)) :=
        ⟨(IsLocalRing.closedPoint (CommRingCat.of p.carrier) : Spec (.of p.carrier))⟩
      have hbase_ne : Nonempty ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj p.base) :=
        hspec_ne.map p.isSpec.inv
      obtain ⟨u₀⟩ := hbase_ne
      obtain ⟨z₀, _⟩ := hZ_surj.1 u₀
      let Z_sch : Scheme.{u} :=
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B p.base.left.obj p.base.left.property).obj Z
      let K := Z_sch.residueField z₀
      let ιZ : Spec K ⟶ Z_sch := Z_sch.fromSpecResidueField z₀
      have hK_in : B.Contains (Spec K) :=
        Stacks.AlgebraicGeometry.BigFppfSite.residueField_spec_contains B Z.left.property z₀
      let Z_K : Stacks.AlgebraicGeometry.BigFppfOver B p.base.left.obj p.base.left.property :=
        Stacks.AlgebraicGeometry.siteObject B p.base.left.obj p.base.left.property hK_in (ιZ ≫ pZ_sch)
      let s_K : Z_K ⟶ Z := Over.homMk (ObjectProperty.homMk ιZ) (by ext; rfl)
      let o_Z : (Stacks.CategoryTheory.presheafOfCategories (yoneda.obj Z ⋙ typeToCat)).obj :=
        ⟨Z_K, Discrete.mk s_K⟩
      let o_FP := EZ.inv.functor.obj o_Z
      have hbase_eq : o_FP.x = Z_K := Functor.congr_obj EZ.inv.w o_Z
      let q : Stacks.AlgebraicGeometry.Stack.FieldValuedPoint B S hS
          (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u + 1} B S hS V_obj).val.val :=
        { carrier := K
          field := inferInstance
          base := o_FP.base
          isSpec := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).mapIso
            (eqToIso (show o_FP.base = (Over.map p.base.hom).obj Z_K by rw [← o_FP.hx, hbase_eq]))
          obj := o_FP.y
          «over» := o_FP.hy }
      refine ⟨Quotient.mk _ q, Quotient.sound ?_⟩
      let r : Stacks.AlgebraicGeometry.Stack.FieldValuedPoint B S hS W_B.val.val :=
        { carrier := K
          field := inferInstance
          base := q.base
          isSpec := q.isSpec
          obj := f_v.hom.hom.toFunctor.obj q.obj
          «over» := (Functor.congr_obj f_v.hom.hom.w q.obj).trans q.over }
      refine ⟨r, ⟨𝟙 r.obj⟩, ?_⟩
      let m_to_one : o_FP.x ⟶ Over.mk (𝟙 _) := Over.homMk o_FP.x.hom (Category.comp_id _)
      let iso_taut := Stacks.CategoryTheory.Functor.TwoYoneda.liftFunctorTautIso
        W_B.val.val.p hpW p.base ⟨p.obj, p.over⟩
      exact ⟨o_FP.iso.inv ≫ y_fun.map m_to_one ≫ iso_taut.hom⟩
  exact ⟨V_obj, hV_obj_aff, f_v, hfv_surj, hfv_flat, hfv_fin, hfv_fp⟩

/-- If `W` is well-nigh affine (via `v : h_V ⟶ W` with `V` affine), `X` is an algebraic stack
with finite inertia, and `f : W ⟶ X` is representable by algebraic spaces (the always-true
property in `IsRepresentableWith`), then `f` is representable by separated algebraic spaces
(Stacks Project, Tag 0DUE, last step of the proof; Tag 04YS). No etale or
stabilizer-preserving hypothesis on `f` is needed. -/
@[blueprint "separated_of_well_nigh_affine_stabilizer"]
theorem separated_of_wellNighAffine_stabilizerPreserving (W X : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W) (hX : IsAlgebraicStack X)
    (hI : ∀ (S : Scheme.{u}) (a : StackInGroupoids.Hom (schemeStack S) X)
      (R : SpaceRep a a), MorphismProperty.presheaf @IsFinite R.isomToBase)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        (@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) yoneda q) v)
    (f : StackInGroupoids.Hom W X)
    (_hfRep : IsRepresentableWith (fun _ _ _ => True) f) :
    IsRepresentableWith IsSeparatedHom f := by
  refine ⟨_hfRep.1, _hfRep.2.1, ?_⟩
  intro T t
  obtain ⟨R, _⟩ := _hfRep.2.2 T t
  refine ⟨R, ?_⟩
  -- Extract étale presentations for R, and smooth atlases + relation presentations for W, X, schemeStack V.
  obtain ⟨U_R, a_R, ha_R⟩ := R.isAlgebraicSpace.exists_etaleAtlas
  let π : EtalePresentation R.space := ⟨U_R, a_R, ha_R⟩
  obtain ⟨AW⟩ := hW.nonempty_smoothAtlas
  obtain ⟨RW, _⟩ := (hW.diagonal AW.U AW.map).2.2 AW.U AW.map
  obtain ⟨U_RW, a_RW, ha_RW⟩ := RW.isAlgebraicSpace.exists_etaleAtlas
  let πW : EtalePresentation RW.space := ⟨U_RW, a_RW, ha_RW⟩
  obtain ⟨AX⟩ := hX.nonempty_smoothAtlas
  obtain ⟨RX, _⟩ := (hX.diagonal AX.U AX.map).2.2 AX.U AX.map
  obtain ⟨U_RX, a_RX, ha_RX⟩ := RX.isAlgebraicSpace.exists_etaleAtlas
  let πX : EtalePresentation RX.space := ⟨U_RX, a_RX, ha_RX⟩
  have hV_alg : IsAlgebraicStack (schemeStack V) :=
    isAlgebraicStack_of_representable v
      ⟨hv.1, hv.2.1, fun U a => let ⟨R', _⟩ := hv.2.2 U a; ⟨R', trivial⟩⟩ hW
  obtain ⟨AV⟩ := hV_alg.nonempty_smoothAtlas
  obtain ⟨RV, _⟩ := (hV_alg.diagonal AV.U AV.map).2.2 AV.U AV.map
  obtain ⟨U_RV, a_RV, ha_RV⟩ := RV.isAlgebraicSpace.exists_etaleAtlas
  let πV : EtalePresentation RV.space := ⟨U_RV, a_RV, ha_RV⟩
  -- Step 1: Build a big fppf site B containing S = ⊤, T, V, the atlases and presentations.
  let S : Scheme.{u} := Limits.terminal Scheme.{u}
  let schemes : ULift.{u} (Fin 10) → Scheme.{u} :=
    fun i => ![S, T, V, AW.U, πW.U, AX.U, πX.U, π.U, AV.U, πV.U] i.down
  let S₀ : Set Scheme.{u} := Set.range schemes
  have : Small.{u} S₀ :=
    small_of_surjective (f := fun i : ULift.{u} (Fin 10) => (⟨schemes i, i, rfl⟩ : S₀))
      (by rintro ⟨_, i, rfl⟩; exact ⟨i, rfl⟩)
  obtain ⟨κ₀, hκ₀, _, _, hS₀_lt⟩ := Stacks.AlgebraicGeometry.exists_size_cutoff S₀
  obtain ⟨κ, hle, hsl, _, hcof⟩ :=
    Stacks.Cardinal.exists_isStrongPrelimit_gt_of_lt_cof κ₀ Cardinal.aleph0
  have hS₀_κ : ∀ Y ∈ S₀, Stacks.AlgebraicGeometry.Scheme.size Y < κ :=
    fun Y hY => (hS₀_lt Y hY).trans hle
  let B : Stacks.AlgebraicGeometry.BigFppfSite.{u} :=
    Stacks.AlgebraicGeometry.BigFppfSite.ofCutoff κ (hκ₀.trans hle) hsl hcof S₀ hS₀_κ
  have hS : B.Contains S := hS₀_κ S ⟨⟨0⟩, rfl⟩
  have hT : B.Contains T := hS₀_κ T ⟨⟨1⟩, rfl⟩
  have hVB : B.Contains V := hS₀_κ V ⟨⟨2⟩, rfl⟩
  have hAW_in : B.Contains AW.U := hS₀_κ AW.U ⟨⟨3⟩, rfl⟩
  have hπW_in : B.Contains πW.U := hS₀_κ πW.U ⟨⟨4⟩, rfl⟩
  have hAX_in : B.Contains AX.U := hS₀_κ AX.U ⟨⟨5⟩, rfl⟩
  have hπX_in : B.Contains πX.U := hS₀_κ πX.U ⟨⟨6⟩, rfl⟩
  have hπ_in : B.Contains π.U := hS₀_κ π.U ⟨⟨7⟩, rfl⟩
  have hAV_in : B.Contains AV.U := hS₀_κ AV.U ⟨⟨8⟩, rfl⟩
  have hπV_in : B.Contains πV.U := hS₀_κ πV.U ⟨⟨9⟩, rfl⟩
  -- Step 2: Lift W, X, f, v to StackOver S (where S = ⊤_ Scheme).
  let toTerminal (F : StackInGroupoids.{u}) : StackInGroupoids.Hom F (schemeStack S) :=
    let pt (U : LocallyDiscrete Scheme.{u}ᵒᵖ) : (schemeStack S).toSchPseudofunctor.obj U :=
      show ULift.{u + 1} (Discrete (U.as.unop ⟶ S)) from ⟨⟨Limits.terminal.from U.as.unop⟩⟩
    let appF (U : LocallyDiscrete Scheme.{u}ᵒᵖ) :
        F.toSchPseudofunctor.obj U ⥤ (schemeStack S).toSchPseudofunctor.obj U :=
      (Functor.const _).obj (pt U)
    have hsub (U : LocallyDiscrete Scheme.{u}ᵒᵖ) (a b : (schemeStack S).toSchPseudofunctor.obj U)
        (x y : a ⟶ b) : x = y :=
      (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
        (yoneda.obj S) a b).elim x y
    { app := fun U => (appF U).toCatHom
      naturality := fun {U₁ U₂} g =>
        { hom := NatTrans.toCatHom₂
            { app := fun _ =>
                eqToHom (by
                  change (⟨⟨Limits.terminal.from U₂.as.unop⟩⟩ : ULift.{u + 1} (Discrete _)) =
                    ⟨⟨g.as.unop ≫ Limits.terminal.from U₁.as.unop⟩⟩
                  congr 2; exact Limits.terminal.hom_ext _ _)
              naturality := fun _ _ _ => hsub U₂ _ _ _ _ }
          inv := NatTrans.toCatHom₂
            { app := fun _ =>
                eqToHom (by
                  change (⟨⟨g.as.unop ≫ Limits.terminal.from U₁.as.unop⟩⟩ : ULift.{u + 1} (Discrete _)) =
                    ⟨⟨Limits.terminal.from U₂.as.unop⟩⟩
                  congr 2; exact Limits.terminal.hom_ext _ _)
              naturality := fun _ _ _ => hsub U₂ _ _ _ _ }
          hom_inv_id := by ext; exact hsub U₂ _ _ _ _
          inv_hom_id := by ext; exact hsub U₂ _ _ _ _ }
      naturality_naturality := fun _ => by ext; exact hsub _ _ _ _ _
      naturality_id := fun U => by ext; exact hsub U _ _ _ _
      naturality_comp := fun _ g => by ext; exact hsub _ _ _ _ _ }
  let W_S : StackOver S := ⟨W, toTerminal W⟩
  let X_S : StackOver S := ⟨X, toTerminal X⟩
  let f_S : StackOver.Hom W_S X_S :=
    StackOver.Hom.mk' f (fun _ _ => Limits.terminal.hom_ext _ _)
  let V_S : StackOver S := ⟨schemeStack V, toTerminal (schemeStack V)⟩
  let v_S : StackOver.Hom V_S W_S :=
    StackOver.Hom.mk' v (fun _ _ => Limits.terminal.hom_ext _ _)
  have hAW_ex : ∃ (A : SmoothAtlas W_S.X.toSchPseudofunctor) (R' : SpaceRep A.map A.map)
      (π' : EtalePresentation R'.space), B.Contains A.U ∧ B.Contains π'.U :=
    ⟨AW, RW, πW, hAW_in, hπW_in⟩
  have hAX_ex : ∃ (A : SmoothAtlas X_S.X.toSchPseudofunctor) (R' : SpaceRep A.map A.map)
      (π' : EtalePresentation R'.space), B.Contains A.U ∧ B.Contains π'.U :=
    ⟨AX, RX, πX, hAX_in, hπX_in⟩
  have hAV_ex : ∃ (A : SmoothAtlas V_S.X.toSchPseudofunctor) (R' : SpaceRep A.map A.map)
      (π' : EtalePresentation R'.space), B.Contains A.U ∧ B.Contains π'.U :=
    ⟨AV, RV, πV, hAV_in, hπV_in⟩
  -- Step 3: Transport to StacksFrontier.AlgebraicGeometry.Stack.AlgebraicStacks B S hS.
  let V_B : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u + 1} B S hS :=
    StacksBridge.toAlgebraicStack.{u, u + 1} B S hS V_S hV_alg hAV_ex
  let W_B : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u + 1} B S hS :=
    StacksBridge.toAlgebraicStack.{u, u + 1} B S hS W_S hW hAW_ex
  let X_B : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u + 1} B S hS :=
    StacksBridge.toAlgebraicStack.{u, u + 1} B S hS X_S hX hAX_ex
  let f_B : W_B ⟶ X_B :=
    StacksBridge.toAlgebraicStackMap.{u, u + 1} B S hS hW hAW_ex hX hAX_ex f_S
  let v_S_B : V_B ⟶ W_B :=
    StacksBridge.toAlgebraicStackMap.{u, u + 1} B S hS hV_alg hAV_ex hW hAW_ex v_S
  -- Step 4: Show W_B is well-nigh affine using V, hV, v, hv.
  have hW_wna : Stacks.AlgebraicGeometry.Stack.IsWellNighAffine.{u, u + 1} B S hS W_B := by
    let V_obj : Stacks.AlgebraicGeometry.BigFppfOver B S hS :=
      Stacks.AlgebraicGeometry.siteObject B S hS hVB (Limits.terminal.from V)
    have hV_obj_aff : IsAffine ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V_obj) := hV
    -- Build the base-change property of v_S_B along any U ∈ B and y : U ⟶ W_B.
    have hbc_v : ∀ (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
        (y : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤ W_B.val.val.obj)
        (_hy : y ⋙ W_B.val.val.p = Over.map U.hom),
        ∃ (Z : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property),
          IsFinite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
            (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom)) ∧
          Flat ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
            (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom)) ∧
          LocallyOfFinitePresentation
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
              (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom)) ∧
          Surjective ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
            (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom)) ∧
          Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom)
              V_B.val.val.p W_B.val.val.p y v_S_B.hom.hom.toFunctor)
            (Stacks.CategoryTheory.presheafOfCategories (yoneda.obj Z ⋙ typeToCat)).p) := by
      let C := Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1}
        (Stacks.AlgebraicGeometry.BigFppfOver B S hS)
      have transport {A₁ A₂ A₁' A₂' : C} {F₁ : A₁ ⟶ A₂} {F₁' : A₁' ⟶ A₂'}
          (hA₁ : A₁ = A₁') (hA₂ : A₂ = A₂') (hF : HEq F₁ F₁')
          (h : ∀ (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
            (y : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤ A₂'.val.obj)
            (_hy : y ⋙ A₂'.val.p = Over.map U.hom),
            ∃ (Z : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property),
              IsFinite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom)) ∧
              Flat ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom)) ∧
              LocallyOfFinitePresentation
                ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                  (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom)) ∧
              Surjective ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom)) ∧
              Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
                (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom)
                  A₁'.val.p A₂'.val.p y F₁'.hom.toFunctor)
                (Stacks.CategoryTheory.presheafOfCategories (yoneda.obj Z ⋙ typeToCat)).p)) :
          ∀ (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
            (y : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤ A₂.val.obj)
            (_hy : y ⋙ A₂.val.p = Over.map U.hom),
            ∃ (Z : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property),
              IsFinite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom)) ∧
              Flat ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom)) ∧
              LocallyOfFinitePresentation
                ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                  (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom)) ∧
              Surjective ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
                (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom)) ∧
              Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
                (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom)
                  A₁.val.p A₂.val.p y F₁.hom.toFunctor)
                (Stacks.CategoryTheory.presheafOfCategories (yoneda.obj Z ⋙ typeToCat)).p) := by
        subst A₁'; subst A₂'; cases eq_of_heq hF; exact h
      have hV_eq := (congrArg Subtype.val
          (StacksBridge.toAlgebraicStack_eq.{u, u + 1} B S hS V_S hV_alg hAV_ex)).trans
        (StacksBridge.toCatFiberedInGroupoids_def B S hS V_S)
      have hW_eq := (congrArg Subtype.val
          (StacksBridge.toAlgebraicStack_eq.{u, u + 1} B S hS W_S hW hAW_ex)).trans
        (StacksBridge.toCatFiberedInGroupoids_def B S hS W_S)
      have hF_heq :=
        (StacksBridge.toAlgebraicStackMap_hom_heq.{u, u + 1} B S hS hV_alg hAV_ex hW hAW_ex v_S).trans
          (StacksBridge.toCatFiberedInGroupoidsMap_heq B S hS v_S)
      refine transport hV_eq hW_eq hF_heq ?_
      intro U y hy
      have hpW : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids
          (StacksBridge.toBigFppfProj B S hS W_S) :=
        StacksBridge.toBigFppfProj_isFiberedInGroupoids B S hS W_S
      let one : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property := Over.mk (𝟙 _)
      obtain ⟨Y, hY⟩ : ∃ Y, y.obj one = Y := ⟨_, rfl⟩
      have hYb : Y.base = (Over.map U.hom).obj one := by
        rw [← hY]
        exact Functor.congr_obj hy one
      obtain ⟨⟨b, β⟩, hβ⟩ := Y
      dsimp only at hYb
      subst hYb
      let τ := pointTrans W.toSchPseudofunctor U.left.obj β
      have hτ : ∀ (T' : Scheme.{u}) (h : T' ⟶ U.left.obj),
          W_S.str ((τ.app (.mk (op T'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T' ⟶ U.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ U.hom.hom :=
        fun _ _ => Limits.terminal.hom_ext _ _
      let P := StacksBridge.mrPointFunctor B S hS W_S U.left.property U.hom.hom τ hτ
      have hP : P ⋙ StacksBridge.toBigFppfProj B S hS W_S = Over.map U.hom :=
        StacksBridge.mrPointFunctor_comp_proj B S hS W_S U.left.property U.hom.hom τ hτ
      obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀ : y.obj one ⟶ P.obj one,
          (StacksBridge.toBigFppfProj B S hS W_S).IsHomLift (𝟙 ((Over.map U.hom).obj one)) θ₀ := by
        rw [hY, show P.obj one = _ from
          StacksBridge.mrPointFunctor_obj B S hS W_S U.left.property U.hom.hom τ hτ one]
        let φ : StacksBridge.ToBigFppfHom (⟨⟨(Over.map U.hom).obj one, β⟩, hβ⟩ :
              StacksBridge.ToBigFppfObj B S hS W_S)
            { base := (Over.map (ObjectProperty.homMk U.hom.hom)).obj one
              fiber := (τ.app (.mk (op one.left.obj))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (one.left.obj ⟶ U.left.obj)) from ⟨⟨one.hom.hom⟩⟩)
              str_eq := hτ _ _ } :=
          ⟨𝟙 _, (Cat.Hom.toNatIso (W.toSchPseudofunctor.mapId (.mk (op U.left.obj)))).inv.app β ≫
            (W.toSchPseudofunctor.map (𝟙 (.mk (op U.left.obj)))).toFunctor.map
              ((Cat.Hom.toNatIso (W.toSchPseudofunctor.mapId (.mk (op U.left.obj)))).inv.app β)⟩
        refine ⟨φ, ?_⟩
        exact StacksBridge.toBigFppfProj_isHomLift_of B S hS φ _ rfl rfl (by simp; rfl)
      obtain ⟨θ, hθ⟩ := exists_verticalIso_of_isTerminal hpW
        (fun k => by
          simpa only [StacksBridge.toBigFppfProj_def] using
            Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hy _ k)
        (fun k => Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq hP _ k)
        Over.mkIdTerminal θ₀ hθ₀
      -- Pull back v along τ using hv.
      obtain ⟨R_v, hRv⟩ := hv.2.2 U.left.obj τ
      obtain ⟨Z_sch, U', q', hq'_prop, ⟨eArrow⟩⟩ := hRv
      have hcomm : yoneda.map q' ≫ eArrow.hom.right = eArrow.hom.left ≫ R_v.toBase :=
        eArrow.hom.w.symm
      have hq'_eq : yoneda.preimage (eArrow.hom.left ≫ R_v.toBase) =
          q' ≫ yoneda.preimage eArrow.hom.right := by
        apply yoneda.map_injective
        simp only [Functor.map_preimage, Functor.map_comp]
        exact hcomm.symm
      have hIso_e' : IsIso (yoneda.preimage eArrow.hom.right) := by
        have h : IsIso (yoneda.map (yoneda.preimage eArrow.hom.right)) := by
          rw [Functor.map_preimage]
          exact inferInstance
        exact isIso_of_fully_faithful yoneda (yoneda.preimage eArrow.hom.right)
      let pZ : Z_sch ⟶ U.left.obj := yoneda.preimage (eArrow.hom.left ≫ R_v.toBase)
      have hZ_fin : IsFinite pZ := by
        rw [show pZ = q' ≫ yoneda.preimage eArrow.hom.right from hq'_eq]
        have : IsFinite q' := hq'_prop.1.1.1
        infer_instance
      have hZ_flat : Flat pZ := by
        rw [show pZ = q' ≫ yoneda.preimage eArrow.hom.right from hq'_eq]
        have : Flat q' := hq'_prop.1.1.2
        infer_instance
      have hZ_lfp : LocallyOfFinitePresentation pZ := by
        rw [show pZ = q' ≫ yoneda.preimage eArrow.hom.right from hq'_eq]
        have : LocallyOfFinitePresentation q' := hq'_prop.1.2
        infer_instance
      have hZ_surj : Surjective pZ := by
        rw [show pZ = q' ≫ yoneda.preimage eArrow.hom.right from hq'_eq]
        have : Surjective q' := hq'_prop.2
        infer_instance
      have : IsFinite pZ := hZ_fin
      have : LocallyOfFiniteType pZ := inferInstance
      have : QuasiCompact pZ := inferInstance
      have hZ_in : B.Contains Z_sch :=
        Stacks.AlgebraicGeometry.Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact
          pZ U.left.property
      let Z : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property :=
        Stacks.AlgebraicGeometry.siteObject B U.left.obj U.left.property hZ_in pZ
      refine ⟨Z, hZ_fin, hZ_flat, hZ_lfp, hZ_surj, ?_⟩
      obtain ⟨Ecore⟩ := StacksBridge.mrNonemptyEquivalenceOver_mixed
        (B := B) (S := S) (hS := hS) (𝒳 := V_S) (𝒴 := W_S)
        (p := v_S) (U := U) (τ := τ) (R := R_v) hτ
      have hE1 := (Stacks.CategoryTheory.TwoFibreProductOver.mapFstIsoEquivalenceOver θ hθ).trans Ecore
      -- Construct the isomorphism of presheaves spaceRestriction R_v ≅ yoneda.obj Z from eArrow.hom.left.
      let F_R : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u :=
        (StacksBridge.spaceRestriction B U.left.obj U.left.property R_v.space R_v.toBase).toFunctor
      have he_left_w : eArrow.hom.left ≫ R_v.toBase = yoneda.map pZ :=
        (Functor.map_preimage yoneda (eArrow.hom.left ≫ R_v.toBase)).symm
      have he_inv_w : eArrow.inv.left ≫ yoneda.map pZ = R_v.toBase := by
        rw [← he_left_w, ← Category.assoc]
        have hinv : eArrow.inv.left ≫ eArrow.hom.left = 𝟙 _ :=
          congrArg Arrow.Hom.left eArrow.inv_hom_id
        rw [hinv, Category.id_comp]
      let eZ : F_R ≅ yoneda.obj Z :=
        NatIso.ofComponents (fun W =>
          { hom := TypeCat.ofHom (fun s =>
              Over.homMk
                (ObjectProperty.homMk (eArrow.inv.left.app (op W.unop.left.obj) s.val) :
                  W.unop.left ⟶ Z.left)
                (by
                  have h1 : (eArrow.inv.left.app (op W.unop.left.obj) s.val) ≫ pZ =
                      R_v.toBase.app (op W.unop.left.obj) s.val :=
                    congrFun (congrArg (fun η => η.app (op W.unop.left.obj)) he_inv_w) s.val
                  have hs := (StacksBridge.mem_spaceRestriction_iff B U.left.obj U.left.property
                    R_v.space R_v.toBase W s.val).1 s.property
                  ext
                  exact h1.trans hs))
            inv := TypeCat.ofHom (fun g =>
              ⟨eArrow.hom.left.app (op W.unop.left.obj) g.left.hom,
                (StacksBridge.mem_spaceRestriction_iff B U.left.obj U.left.property
                  R_v.space R_v.toBase W _).2 (by
                  have h1 := congrFun (congrArg (fun η => η.app (op W.unop.left.obj)) he_left_w) g.left.hom
                  refine h1.trans ?_
                  change g.left.hom ≫ pZ = B.inclusion.map W.unop.hom
                  exact congrArg InducedCategory.Hom.hom (Over.w g))⟩)
            hom_inv_id := by
              ext s
              apply Subtype.ext
              have hinv : eArrow.inv.left ≫ eArrow.hom.left = 𝟙 _ :=
                congrArg Arrow.Hom.left eArrow.inv_hom_id
              exact congrFun (congrArg (fun η => η.app (op W.unop.left.obj)) hinv) s.val
            inv_hom_id := by
              ext g
              apply Over.OverMorphism.ext
              ext
              have hinv : eArrow.hom.left ≫ eArrow.inv.left = 𝟙 _ :=
                congrArg Arrow.Hom.left eArrow.hom_inv_id
              exact congrFun (congrArg (fun η => η.app (op W.unop.left.obj)) hinv) g.left.hom })
          (fun {W₁ W₂} g => by
            ext s
            apply Over.OverMorphism.ext
            ext
            exact NatTrans.naturality_apply eArrow.inv.left
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map g.unop).op s.val)
      have hdisc_ext : ∀ {X : Type u} {a b : Discrete X} (u w : a ⟶ b), u = w :=
        fun _ _ => by exact Subsingleton.elim _ _
      let eZ_eqv : Stacks.StacksRepresentableCFG.EquivalenceOver
          (Stacks.CategoryTheory.presheafOfCategories (F_R ⋙ typeToCat)).p
          (Stacks.CategoryTheory.presheafOfCategories (yoneda.obj Z ⋙ typeToCat)).p :=
        { hom :=
            { functor :=
                { obj := fun x => ⟨x.base, Discrete.mk (eZ.hom.app (op x.base) x.fiber.as)⟩
                  map := fun {x y} k =>
                    ⟨k.base, Discrete.eqToHom (by
                      have hx := Discrete.eq_of_hom k.fiber
                      have hnat := NatTrans.naturality_apply eZ.hom k.base.op y.fiber.as
                      exact (congrArg (eZ.hom.app (op x.base)) hx).trans hnat)⟩
                  map_id := fun _ => Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl (hdisc_ext _ _)
                  map_comp := fun _ _ => Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl (hdisc_ext _ _) }
              w := rfl }
          inv :=
            { functor :=
                { obj := fun x => ⟨x.base, Discrete.mk (eZ.inv.app (op x.base) x.fiber.as)⟩
                  map := fun {x y} k =>
                    ⟨k.base, Discrete.eqToHom (by
                      have hx := Discrete.eq_of_hom k.fiber
                      have hnat := NatTrans.naturality_apply eZ.inv k.base.op y.fiber.as
                      exact (congrArg (eZ.inv.app (op x.base)) hx).trans hnat)⟩
                  map_id := fun _ => Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl (hdisc_ext _ _)
                  map_comp := fun _ _ => Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl (hdisc_ext _ _) }
              w := rfl }
          unitIso := NatIso.ofComponents
            (fun x =>
              { hom := ⟨𝟙 x.base, Discrete.eqToHom (by
                  have h : eZ.inv.app (op x.base) (eZ.hom.app (op x.base) x.fiber.as) = x.fiber.as :=
                    congrFun (congrArg (fun η => η.app (op x.base)) eZ.hom_inv_id) x.fiber.as
                  have hid : F_R.map (𝟙 (op x.base)) (eZ.inv.app (op x.base) (eZ.hom.app (op x.base) x.fiber.as)) =
                      eZ.inv.app (op x.base) (eZ.hom.app (op x.base) x.fiber.as) := by
                    rw [F_R.map_id]; rfl
                  exact h.symm.trans hid.symm)⟩
                inv := ⟨𝟙 x.base, Discrete.eqToHom (by
                  have h : eZ.inv.app (op x.base) (eZ.hom.app (op x.base) x.fiber.as) = x.fiber.as :=
                    congrFun (congrArg (fun η => η.app (op x.base)) eZ.hom_inv_id) x.fiber.as
                  have hid : F_R.map (𝟙 (op x.base)) x.fiber.as = x.fiber.as := by
                    rw [F_R.map_id]; rfl
                  exact h.trans hid.symm)⟩
                hom_inv_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id _) (hdisc_ext _ _)
                inv_hom_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id _) (hdisc_ext _ _) })
            (fun _ => Pseudofunctor.CoGrothendieck.Hom.ext _ _
              ((Category.comp_id _).trans (Category.id_comp _).symm) (hdisc_ext _ _))
          counitIso := NatIso.ofComponents
            (fun x =>
              { hom := ⟨𝟙 x.base, Discrete.eqToHom (by
                  have h : eZ.hom.app (op x.base) (eZ.inv.app (op x.base) x.fiber.as) = x.fiber.as :=
                    congrFun (congrArg (fun η => η.app (op x.base)) eZ.inv_hom_id) x.fiber.as
                  have hid : (yoneda.obj Z).map (𝟙 (op x.base)) x.fiber.as = x.fiber.as := by
                    rw [(yoneda.obj Z).map_id]; rfl
                  exact h.trans hid.symm)⟩
                inv := ⟨𝟙 x.base, Discrete.eqToHom (by
                  have h : eZ.hom.app (op x.base) (eZ.inv.app (op x.base) x.fiber.as) = x.fiber.as :=
                    congrFun (congrArg (fun η => η.app (op x.base)) eZ.inv_hom_id) x.fiber.as
                  have hid : (yoneda.obj Z).map (𝟙 (op x.base)) (eZ.hom.app (op x.base) (eZ.inv.app (op x.base) x.fiber.as)) =
                      eZ.hom.app (op x.base) (eZ.inv.app (op x.base) x.fiber.as) := by
                    rw [(yoneda.obj Z).map_id]; rfl
                  exact h.symm.trans hid.symm)⟩
                hom_inv_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id _) (hdisc_ext _ _)
                inv_hom_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id _) (hdisc_ext _ _) })
            (fun _ => Pseudofunctor.CoGrothendieck.Hom.ext _ _
              ((Category.comp_id _).trans (Category.id_comp _).symm) (hdisc_ext _ _))
          unit_over := by
            refine Stacks.StacksRepresentableCFG.whiskerRight_eq_eqToHom _ _ _ (fun x => ?_)
            exact CategoryTheory.IsHomLift.of_fac' _ _ _ rfl rfl (by
              change 𝟙 x.base = eqToHom rfl ≫ 𝟙 x.base ≫ eqToHom rfl
              simp)
          counit_over := by
            refine Stacks.StacksRepresentableCFG.whiskerRight_eq_eqToHom _ _ _ (fun x => ?_)
            exact CategoryTheory.IsHomLift.of_fac' _ _ _ rfl rfl (by
              change 𝟙 x.base = eqToHom rfl ≫ 𝟙 x.base ≫ eqToHom rfl
              simp) }
      have hE2 := hE1.trans eZ_eqv
      have hproj_eq : ∀ {pV pV' : StacksBridge.ToBigFppfObj B S hS V_S ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS}
          {pW pW' : StacksBridge.ToBigFppfObj B S hS W_S ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS}
          {Fv Fv' : StacksBridge.ToBigFppfObj B S hS V_S ⥤ StacksBridge.ToBigFppfObj B S hS W_S}
          (hpV : pV = pV') (hpW : pW = pW') (hFv : Fv = Fv')
          (y' : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤ StacksBridge.ToBigFppfObj B S hS W_S),
          Stacks.StacksRepresentableCFG.EquivalenceOver
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom) pV pW y' Fv)
            (Stacks.CategoryTheory.presheafOfCategories (yoneda.obj Z ⋙ typeToCat)).p →
          Stacks.StacksRepresentableCFG.EquivalenceOver
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom) pV' pW' y' Fv')
            (Stacks.CategoryTheory.presheafOfCategories (yoneda.obj Z ⋙ typeToCat)).p := by
        intro _ _ _ _ _ _ hpV hpW hFv _ h
        subst hpV; subst hpW; subst hFv; exact h
      exact ⟨hproj_eq (StacksBridge.toBigFppfProj_def B S hS V_S)
        (StacksBridge.toBigFppfProj_def B S hS W_S)
        (StacksBridge.toBigFppfFunctor_def B S hS v_S) y hE2⟩
    -- Show v_S_B is representable by algebraic spaces.
    have hrep_vS : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces B S hS v_S_B.hom.hom := by
      intro U _ _ y hy
      obtain ⟨Z, _, _, _, _, ⟨E⟩⟩ := hbc_v U y hy
      exact ⟨yoneda.obj Z, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B U.left.obj U.left.property Z, ⟨E⟩⟩
    -- Build the equivalence k : schemeStack B S hS V_obj ⟶ V_B over BigFppfOver B S hS.
    have hV_eq : V_B.val = StacksBridge.toCatFiberedInGroupoids B S hS V_S :=
      congrArg Subtype.val
        (StacksBridge.toAlgebraicStack_eq.{u, u + 1} B S hS V_S hV_alg hAV_ex)
    have hV_eq2 := StacksBridge.toCatFiberedInGroupoids_def B S hS V_S
    have hsubV : ∀ (U : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (a b : (schemeStack V).toSchPseudofunctor.obj U) (x y : a ⟶ b), x = y :=
      fun U a b x y =>
        (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
          (yoneda.obj V) a b).elim x y
    let p_V : StacksBridge.ToBigFppfObj B S hS V_S ⥤ Stacks.AlgebraicGeometry.BigFppfOver B S hS :=
      { obj := fun a => a.base
        map := fun f => f.base
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    have hp_V_fib : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p_V := by
      have h := StacksBridge.toBigFppfProj_isFiberedInGroupoids B S hS V_S
      rwa [StacksBridge.toBigFppfProj_def B S hS V_S] at h
    let mk_equiv_k {A : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1}
        (Stacks.AlgebraicGeometry.BigFppfOver B S hS)}
        (hA : A = Stacks.CategoryTheory.CatFiberedInGroupoids.mk
          { obj := StacksBridge.ToBigFppfObj B S hS V_S
            category := inferInstance
            p := p_V }
          hp_V_fib) :
        { k : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V_obj ⟶ A //
          (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor k).IsEquivalence } := by
      subst hA
      let k₀_fun : Over V_obj ⥤ StacksBridge.ToBigFppfObj B S hS V_S :=
        { obj := fun a =>
            { base := a.left
              fiber := show ULift.{u + 1} (Discrete (a.left.left.obj ⟶ V)) from ⟨⟨a.hom.left.hom⟩⟩
              str_eq := Limits.terminal.hom_ext _ _ }
          map := fun {a b} g =>
            ⟨g.left, eqToHom (by
              change (⟨⟨a.hom.left.hom⟩⟩ : ULift.{u + 1} (Discrete _)) =
                ⟨⟨g.left.left.hom ≫ b.hom.left.hom⟩⟩
              congr 2
              exact (congrArg (fun u => u.left.hom) (Over.w g)).symm)⟩
          map_id := fun _ => Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl (hsubV _ _ _ _ _)
          map_comp := fun _ _ => Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl (hsubV _ _ _ _ _) }
      have hk₀_faith : k₀_fun.Faithful := ⟨fun {a b} g₁ g₂ h => by
        apply Over.OverMorphism.ext
        exact congrArg Pseudofunctor.CoGrothendieck.Hom.base h⟩
      have hk₀_full : k₀_fun.Full := ⟨fun {a b} φ =>
        ⟨Over.homMk φ.base (by
          ext
          exact (Discrete.eq_of_hom φ.fiber).symm),
          Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl (hsubV _ _ _ _ _)⟩⟩
      have hk₀_ess : k₀_fun.EssSurj := ⟨fun x =>
        ⟨Over.mk (Over.homMk (ObjectProperty.homMk x.fiber.down.as : x.base.left ⟶ V_obj.left)
            (by ext; exact Limits.terminal.hom_ext _ _) : x.base ⟶ V_obj),
          ⟨{ hom := ⟨𝟙 x.base, eqToHom (by
                change x.fiber = ⟨⟨𝟙 _ ≫ x.fiber.down.as⟩⟩
                rw [Category.id_comp]; rfl)⟩
             inv := ⟨𝟙 x.base, eqToHom (by
                change (⟨⟨x.fiber.down.as⟩⟩ : ULift.{u + 1} (Discrete _)) =
                  ⟨⟨𝟙 _ ≫ x.fiber.down.as⟩⟩
                rw [Category.id_comp])⟩
             hom_inv_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id _) (hsubV _ _ _ _ _)
             inv_hom_id := Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.comp_id _) (hsubV _ _ _ _ _) }⟩⟩⟩
      let k₀ : Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS V_obj ⟶
          Stacks.CategoryTheory.CatFiberedInGroupoids.mk
            { obj := StacksBridge.ToBigFppfObj B S hS V_S
              category := inferInstance
              p := p_V }
            hp_V_fib :=
        CategoryTheory.Bicategory.InducedBicategory.mkHom
          { toFunctor := k₀_fun
            w := rfl }
      exact ⟨k₀, ⟨hk₀_faith, hk₀_full, hk₀_ess⟩⟩
    have hV_eq_full : V_B.val = Stacks.CategoryTheory.CatFiberedInGroupoids.mk
        { obj := StacksBridge.ToBigFppfObj B S hS V_S
          category := inferInstance
          p := p_V }
        hp_V_fib :=
      hV_eq.trans hV_eq2
    let ⟨k_cat, hk_equiv⟩ := mk_equiv_k hV_eq_full
    let k : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u + 1} B S hS V_obj ⟶ V_B :=
      CategoryTheory.Bicategory.InducedBicategory.mkHom k_cat
    let f_v : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u + 1} B S hS V_obj ⟶ W_B :=
      k ≫ v_S_B
    -- Transfer hbc_v and hrep_vS to f_v via hk_equiv.
    have hbc_fv : ∀ (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
        (y : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property ⥤ W_B.val.val.obj)
        (_hy : y ⋙ W_B.val.val.p = Over.map U.hom),
        ∃ (Z : Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property),
          IsFinite ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
            (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom)) ∧
          Flat ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
            (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom)) ∧
          LocallyOfFinitePresentation
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
              (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom)) ∧
          Surjective ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B U.left.obj U.left.property).map
            (show Z ⟶ Over.mk (𝟙 _) from Over.homMk Z.hom)) ∧
          Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
            (Stacks.CategoryTheory.TwoFibreProductOver.fst (Over.map U.hom)
              (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u + 1} B S hS V_obj).val.val.p
              W_B.val.val.p y f_v.hom.hom.toFunctor)
            (Stacks.CategoryTheory.presheafOfCategories (yoneda.obj Z ⋙ typeToCat)).p) := by
      intro U y hy
      obtain ⟨Z, h1, h2, h3, h4, ⟨E⟩⟩ := hbc_v U y hy
      have : k.hom.hom.toFunctor.IsEquivalence := hk_equiv
      obtain ⟨E0⟩ := Stacks.AlgebraicGeometry.Stack.nonempty_equivalenceOver_fst_of_equivalence_source
        B S hS k.hom.hom v_S_B.hom.hom U y hy
      exact ⟨Z, h1, h2, h3, h4, ⟨E0.trans E⟩⟩
    have hrep_fv : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces B S hS f_v.hom.hom := by
      intro U _ _ y hy
      obtain ⟨Z, _, _, _, _, ⟨E⟩⟩ := hbc_fv U y hy
      exact ⟨yoneda.obj Z, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B U.left.obj U.left.property Z, ⟨E⟩⟩
    exact isWellNighAffine_of_scheme_bc hS V_obj hV_obj_aff f_v hbc_fv hrep_fv
  -- Step 5: Show X_B has finite inertia using hI.
  have hX_fin : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsFinite B S hS
      (Stacks.AlgebraicGeometry.Stack.inertiaProjectionAlgebraicStacks B S hS X_B) :=
    StacksBridge.isFinite_inertiaProjection_toAlgebraicStack.{u, u + 1} B hS X_S hX hAX_ex hI
  -- Step 6: Apply 0DUM, 0CL0, and 050M/050N to conclude f_B is separated.
  have hW_sep : Stacks.AlgebraicGeometry.Stack.IsSeparatedOver.{u, u + 1} B S hS W_B :=
    Stacks.AlgebraicGeometry.Stack.isSeparatedOver_of_isWellNighAffine B S hS W_B hW_wna
  have hΔ_sep : Stacks.AlgebraicGeometry.Stack.IsSeparated.{u, u, u + 1} B S hS
      (Stacks.AlgebraicGeometry.Stack.relativeDiagonal.{u, u, u + 1} B S hS X_B.val
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u + 1} B S hS
          (Over.mk (𝟙 (B.obj hS)))).val
        (Stacks.AlgebraicGeometry.Stack.structureMorphism B S hS X_B).hom) :=
    Stacks.AlgebraicGeometry.Stack.isSeparated_relativeDiagonal_structureMorphism_of_isFinite_inertia
      B S hS X_B hX_fin
  have hf_sep : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSeparated B S hS f_B :=
    Stacks.AlgebraicGeometry.Stack.isSeparated_of_isSeparatedOver_of_isSeparated_diagonal
      B S hS f_B hW_sep hΔ_sep
  -- Step 7: Transport separatedness of the pullback R.space ⟶ h_T back to IsSeparatedHom.
  let T_obj : Stacks.AlgebraicGeometry.BigFppfOver B S hS :=
    Stacks.AlgebraicGeometry.siteObject B S hS hT (Limits.terminal.from T)
  have hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B T_obj.left.obj T_obj.left.property
      (StacksBridge.spaceRestriction B T_obj.left.obj T_obj.left.property R.space R.toBase).toFunctor :=
    StacksBridge.isAlgebraicSpace_spaceRestriction B T_obj.left.obj T_obj.left.property
      R.space R.isAlgebraicSpace R.toBase π hπ_in
  refine (StacksBridge.isSeparatedHom_iff_isSeparated_spaceRestriction B S hS T_obj
    R.space R.isAlgebraicSpace R.toBase π hπ_in hG).2 ?_
  let G_alg : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS :=
    ⟨((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T_obj.left.obj S T_obj.left.property hS T_obj.hom).obj
      ⟨(StacksBridge.spaceRestriction B T_obj.left.obj T_obj.left.property R.space R.toBase).toFunctor, hG⟩).obj.left,
     ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T_obj.left.obj S T_obj.left.property hS T_obj.hom).obj
      ⟨(StacksBridge.spaceRestriction B T_obj.left.obj T_obj.left.property R.space R.toBase).toFunctor, hG⟩).property⟩
  let T_alg : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS :=
    ⟨yoneda.obj (Over.mk T_obj.hom), Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS _⟩
  let q_S : G_alg.obj ⟶ T_alg.obj :=
    (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS T_obj
      ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B T_obj.left.obj S T_obj.left.property hS T_obj.hom).obj
        ⟨(StacksBridge.spaceRestriction B T_obj.left.obj T_obj.left.property R.space R.toBase).toFunctor, hG⟩)).hom
  refine (Stacks.AlgebraicGeometry.Space.isSeparated_iff_universallyClosed_pullback_diagonal
    B S hS G_alg.property T_alg.property q_S).2 ?_
  refine Stacks.AlgebraicGeometry.Space.universallyClosed_of_isClosedMorphism_yoneda
    B S hS (Limits.pullback.diagonal q_S) ?_
  intro U g
  have hpr : Stacks.AlgebraicGeometry.Space.IsProper B S hS
      (Limits.pullback.fst g (Limits.pullback.diagonal q_S)) :=
    isProper_pullback_diagonal_of_isProper_relativeDiagonal hS f_S
      ((congrArg Subtype.val
        (StacksBridge.toAlgebraicStack_eq.{u, u + 1} B S hS W_S hW hAW_ex)))
      ((congrArg Subtype.val
        (StacksBridge.toAlgebraicStack_eq.{u, u + 1} B S hS X_S hX hAX_ex)))
      (StacksBridge.toAlgebraicStackMap_hom_heq.{u, u + 1} B S hS hW hAW_ex hX hAX_ex f_S)
      hf_sep T_obj t (fun _ _ => Limits.terminal.hom_ext _ _) R hG U g
  have huc := Stacks.AlgebraicGeometry.Space.IsProper.universallyClosed B S hS hpr
  have hcl := huc (yoneda.obj U) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U) (𝟙 _)
  let e_fst : Limits.pullback (𝟙 (yoneda.obj U)) (Limits.pullback.fst g (Limits.pullback.diagonal q_S)) ≅
      Limits.pullback g (Limits.pullback.diagonal q_S) :=
    asIso (Limits.pullback.snd (𝟙 (yoneda.obj U)) (Limits.pullback.fst g (Limits.pullback.diagonal q_S)))
  have he_fst : e_fst.inv ≫
      Limits.pullback.fst (𝟙 (yoneda.obj U)) (Limits.pullback.fst g (Limits.pullback.diagonal q_S)) =
      Limits.pullback.fst g (Limits.pullback.diagonal q_S) := by
    have hc : Limits.pullback.fst (𝟙 (yoneda.obj U)) (Limits.pullback.fst g (Limits.pullback.diagonal q_S)) =
        e_fst.hom ≫ Limits.pullback.fst g (Limits.pullback.diagonal q_S) := by
      simpa [e_fst] using
        (Limits.pullback.condition (f := 𝟙 (yoneda.obj U)) (g := Limits.pullback.fst g (Limits.pullback.diagonal q_S)))
    rw [hc, Iso.inv_hom_id_assoc]
  rw [← he_fst]
  exact Stacks.AlgebraicGeometry.Space.isClosedMorphism_comp B S hS _ _
    (Stacks.AlgebraicGeometry.Space.isClosedMorphism_of_isIso B S hS e_fst.inv) hcl

end HodgeAtoms.Stack
