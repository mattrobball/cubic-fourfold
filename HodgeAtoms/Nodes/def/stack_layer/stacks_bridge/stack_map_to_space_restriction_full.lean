module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.restriction_map_to_space
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_space_presentation
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.repEtale_to_repSmooth
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import StacksFrontier.AlgebraicGeometry.Stacks.PresheafFibredCategoryHomGluing
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_map_to_space_extend
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_map_to_space_unique

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u


/-- Evaluation of a morphism from a restricted stack to the fibred category of a restricted
algebraic space: chosen sections, their values under the morphism, and the fibre
characterization of those sections. -/
private theorem exists_sect_map_aux {S : Scheme.{u}} (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains S)
    (X : StackOver S)
    (M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S))
    (f : toCatFiberedInGroupoids B S hS X ⟶ Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
      (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor) :
    ∃ sect : ∀ a : ToBigFppfObj B S hS X,
        (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.obj (op a.base),
      (∀ a, f.hom.obj (toCatFiberedInGroupoidsObj B S hS a) =
        ⟨a.base, Discrete.mk (sect a)⟩) ∧
      ∀ a, (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.map
          (eqToHom (((BasedFunctor.w_obj f.hom
            (toCatFiberedInGroupoidsObj B S hS a)).trans
            (toCatFiberedInGroupoids_p_obj B S hS a)).symm)).op
          (f.hom.obj (toCatFiberedInGroupoidsObj B S hS a)).fiber.as = sect a := by
  let F : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
    (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor
  have hb : ∀ a : ToBigFppfObj B S hS X,
      (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F).val.p.obj
        (f.hom.obj (toCatFiberedInGroupoidsObj B S hS a)) = a.base := fun a =>
    (BasedFunctor.w_obj f.hom (toCatFiberedInGroupoidsObj B S hS a)).trans
      (toCatFiberedInGroupoids_p_obj B S hS a)
  have hsect : ∀ a : ToBigFppfObj B S hS X, ∃ x : F.obj (op a.base),
      f.hom.obj (toCatFiberedInGroupoidsObj B S hS a) = ⟨a.base, Discrete.mk x⟩ := by
    intro a
    cases hza : f.hom.obj (toCatFiberedInGroupoidsObj B S hS a) with
    | mk bz fz =>
      have hbz : bz = a.base :=
        (congrArg Pseudofunctor.CoGrothendieck.base hza).symm.trans (hb a)
      subst hbz
      refine ⟨fz.as, ?_⟩
      cases fz
      rfl
  choose sect hsect_eq using hsect
  have hsect_fiber : ∀ a : ToBigFppfObj B S hS X,
      F.map (eqToHom (hb a).symm).op
        (f.hom.obj (toCatFiberedInGroupoidsObj B S hS a)).fiber.as = sect a := by
    intro a
    have hgen : ∀ (z : (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F).val.obj)
        (h : (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F).val.p.obj z = a.base)
        (_hz : z = f.hom.obj (toCatFiberedInGroupoidsObj B S hS a)),
        F.map (eqToHom h.symm).op z.fiber.as = sect a := by
      intro z h hz
      obtain ⟨bz, fz⟩ := z
      have hbz : bz = a.base := h
      subst hbz
      have hsecta : sect a = fz.as := by
        have e : (⟨a.base, fz⟩ : (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS F).val.obj) =
            ⟨a.base, Discrete.mk (sect a)⟩ := hz.trans (hsect_eq a)
        injection e with _ ef
        exact (congrArg (fun w => w.as) ef).symm
      rw [hsecta]
      have hr : h = rfl := Subsingleton.elim _ _
      subst hr
      show (ConcreteCategory.hom (F.map (eqToHom rfl).op)) fz.as = fz.as
      rw [eqToHom_refl, CategoryTheory.op_id]
      exact congrArg (fun ψ => ψ fz.as) (CategoryTheory.Functor.map_id F (op a.base))
    exact hgen _ (hb a) rfl
  exact ⟨sect, hsect_eq, hsect_fiber⟩

/-- Naturality of the chosen sections of a morphism from a restricted stack to the fibred
category of a restricted algebraic space. -/
private theorem sect_map_aux {S : Scheme.{u}} (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains S)
    (X : StackOver S)
    (M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S))
    (f : toCatFiberedInGroupoids B S hS X ⟶ Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
      (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor)
    (sect : ∀ a : ToBigFppfObj B S hS X,
      (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.obj (op a.base))
    (hb : ∀ a : ToBigFppfObj B S hS X,
      (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
        (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor).val.p.obj
        (f.hom.obj (toCatFiberedInGroupoidsObj B S hS a)) = a.base)
    (hsect_fiber : ∀ a : ToBigFppfObj B S hS X,
      (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.map (eqToHom (hb a).symm).op
        (f.hom.obj (toCatFiberedInGroupoidsObj B S hS a)).fiber.as = sect a) :
    ∀ {a b : ToBigFppfObj B S hS X} (m : a ⟶ b),
      sect a = (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.map m.base.op (sect b) := by
    let F : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
      (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor
    intro a b m
    let m' : toCatFiberedInGroupoidsObj B S hS a ⟶ toCatFiberedInGroupoidsObj B S hS b :=
      (toCatFiberedInGroupoids_hom_eq B S hS).symm ▸ m
    have hm'eq : (toCatFiberedInGroupoids_hom_eq B S hS) ▸ m' = m := by
      show cast (toCatFiberedInGroupoids_hom_eq B S hS)
          (cast (toCatFiberedInGroupoids_hom_eq B S hS).symm m) = m
      rw [cast_cast,
        show (toCatFiberedInGroupoids_hom_eq B S hS).symm.trans
            (toCatFiberedInGroupoids_hom_eq B S hS) = rfl from Subsingleton.elim _ _]
      exact eq_of_heq (cast_heq _ _)
    have hφ : (f.hom.map m').base =
        eqToHom (hb a) ≫ m.base ≫ eqToHom (hb b).symm :=
      (Stacks.AlgebraicGeometry.Stack.fibredCategory_p_map (f.hom.map m')).symm.trans
        ((Functor.congr_hom f.hom.w m').trans (by
          rw [toCatFiberedInGroupoids_val_p_map, hm'eq, ← Category.assoc, ← Category.assoc,
            ← Category.assoc, eqToHom_trans, Category.assoc, eqToHom_trans, Category.assoc]))
    calc sect a = F.map (eqToHom (hb a).symm).op
            (F.map (f.hom.map m').base.op
              (f.hom.obj (toCatFiberedInGroupoidsObj B S hS b)).fiber.as) := by
          rw [← hsect_fiber a,
            Stacks.AlgebraicGeometry.Stack.fibredCategory_fiber_eq (f.hom.map m')]
      _ = F.map (eqToHom (hb a).symm ≫ (f.hom.map m').base).op
            (f.hom.obj (toCatFiberedInGroupoidsObj B S hS b)).fiber.as := by
          exact ((ConcreteCategory.comp_apply (F.map (f.hom.map m').base.op)
              (F.map (eqToHom (hb a).symm).op)
              ((f.hom.obj (toCatFiberedInGroupoidsObj B S hS b)).fiber.as)).symm.trans
            (congrArg (fun ψ => ψ
              ((f.hom.obj (toCatFiberedInGroupoidsObj B S hS b)).fiber.as))
              (F.map_comp (f.hom.map m').base.op (eqToHom (hb a).symm).op)).symm).trans
            (congrArg (fun ψ => F.map ψ
              ((f.hom.obj (toCatFiberedInGroupoidsObj B S hS b)).fiber.as))
              (CategoryTheory.op_comp (f := eqToHom (hb a).symm)
                (g := (f.hom.map m').base))).symm
      _ = F.map (m.base ≫ eqToHom (hb b).symm).op
            (f.hom.obj (toCatFiberedInGroupoidsObj B S hS b)).fiber.as := by
          rw [hφ]
          have hmorph : eqToHom (hb a).symm ≫ eqToHom (hb a) ≫ m.base ≫
                eqToHom (hb b).symm =
              m.base ≫ eqToHom (hb b).symm := by
            have htr : (hb a).symm.trans (hb a) = rfl := Subsingleton.elim _ _
            rw [← Category.assoc, ← Category.assoc, eqToHom_trans, htr, eqToHom_refl,
              Category.id_comp]
          exact congrArg (fun ψ : (a.base ⟶
              (f.hom.obj (toCatFiberedInGroupoidsObj B S hS b)).base) => F.map ψ.op
            ((f.hom.obj (toCatFiberedInGroupoidsObj B S hS b)).fiber.as)) hmorph
      _ = F.map m.base.op (sect b) := by
          rw [← hsect_fiber b]
          exact (congrArg (fun ψ => F.map ψ
              ((f.hom.obj (toCatFiberedInGroupoidsObj B S hS b)).fiber.as))
            (CategoryTheory.op_comp (f := m.base) (g := eqToHom (hb b).symm))).trans
            ((congrArg (fun ψ => ψ
              ((f.hom.obj (toCatFiberedInGroupoidsObj B S hS b)).fiber.as))
              (F.map_comp (eqToHom (hb b).symm).op m.base.op)).trans
              (ConcreteCategory.comp_apply (F.map (eqToHom (hb b).symm).op) (F.map m.base.op)
                ((f.hom.obj (toCatFiberedInGroupoidsObj B S hS b)).fiber.as)))

/-- A morphism from the restriction of an algebraic stack to the restriction of an algebraic
space extends uniquely to a morphism over the base on all schemes. -/
@[blueprint "def.stack_layer.stacks_bridge.stack_map_to_space_restriction_full"]
theorem existsUnique_stackHom_of_restrictionMap_to_space {S : Scheme.{u}}
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains S) (X : StackOver S)
    (hXalg : IsAlgebraicStack X.X)
    (hAX : ∃ (A : SmoothAtlas X.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (M : Over (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj S))
    (πM : EtalePresentation M.left.obj) (hπM : B.Contains πM.U)
    (f : toCatFiberedInGroupoids B S hS X ⟶ Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
      (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor) :
    ∃! p : StackOver.Hom X (StackOver.ofAlgSpace M),
      ∀ a : ToBigFppfObj B S hS X,
        ∃ x : (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.obj (op a.base),
          x.1 = pt M.left.obj ((p.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber) ∧
          f.hom.obj (toCatFiberedInGroupoidsObj B S hS a) = ⟨a.base, Discrete.mk x⟩ := by
  obtain ⟨A, R, π, hAU, hπU⟩ := hAX
  obtain ⟨sect, hsect_eq, hsect_fiber⟩ := exists_sect_map_aux B hS X M f
  have hb : ∀ a : ToBigFppfObj B S hS X,
      (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
        (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor).val.p.obj
        (f.hom.obj (toCatFiberedInGroupoidsObj B S hS a)) = a.base := fun a =>
    (BasedFunctor.w_obj f.hom (toCatFiberedInGroupoidsObj B S hS a)).trans
      (toCatFiberedInGroupoids_p_obj B S hS a)
  have hsect_map : ∀ {a b : ToBigFppfObj B S hS X} (m : a ⟶ b),
      sect a = (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor.map
        m.base.op (sect b) :=
    sect_map_aux B hS X M f sect hb hsect_fiber
  obtain ⟨p, hp⟩ := exists_stackHom_of_sect_map B hS X A R π hAU hπU M sect hsect_map
  have hatlas_iso : ∀ {T : Scheme.{u}} (s : T ⟶ A.U),
      ((X.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
        ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) ≅
      ((A.map.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) := by
    intro T s
    have h := (Cat.Hom.toNatIso (A.map.naturality s.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
    refine h.symm ≪≫ eqToIso (congrArg ((A.map.app (.mk (op T))).toFunctor.obj) ?_)
    apply pt_injective
    show pt (yoneda.obj A.U)
        (((CategoryTheory.Pseudofunctor.ofPresheaf (yoneda.obj A.U)).map
          s.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) = s
    rw [pt_map (yoneda.obj A.U) s (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)]
    have hpt : pt (yoneda.obj A.U)
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩) = 𝟙 A.U := rfl
    rw [hpt]
    simp
  have hstr_atlas : ∀ {T : Scheme.{u}} (s : T ⟶ A.U),
      X.str ((A.map.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩)) = s ≫ X.atlasStr A := by
    intro T s
    calc X.str ((A.map.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨s⟩⟩))
        = X.str ((X.X.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op A.U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) :=
          hom_eq (yoneda.obj S)
            ((X.toBase.app (.mk (op T))).toFunctor.map (hatlas_iso s).inv)
      _ = s ≫ X.atlasStr A := str_pullback X s _
  let atlasObj : ∀ {V : Scheme.{u}}, B.Contains V → (V ⟶ A.U) → ToBigFppfObj B S hS X :=
    fun {V} hV s => ⟨⟨Stacks.AlgebraicGeometry.siteObject B S hS hV (s ≫ X.atlasStr A),
      (A.map.app (.mk (op V))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V ⟶ A.U)) from ⟨⟨s⟩⟩)⟩, hstr_atlas s⟩
  set aU : ToBigFppfObj B S hS X := atlasObj hAU (𝟙 A.U) with haUdef
  refine ⟨p, ?_, ?_⟩
  · intro a
    exact ⟨sect a, hp a, hsect_eq a⟩
  intro q hq
  have hptq : pt M.left.obj ((q.left.app (.mk (op A.U))).toFunctor.obj
        ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) = (sect aU).1 := by
    obtain ⟨x, hx1, hx2⟩ := hq aU
    have he : (⟨aU.base, Discrete.mk x⟩ :
        (Stacks.AlgebraicGeometry.Stack.fibredCategory B S hS
          (spaceRestriction B S hS M.left.obj M.hom.hom).toFunctor).val.obj) =
        ⟨aU.base, Discrete.mk (sect aU)⟩ := hx2.symm.trans (hsect_eq aU)
    injection he with _ hf
    have hxx : x = sect aU := congrArg (fun w => w.as) hf
    exact hx1.symm.trans (congrArg Subtype.val hxx)
  have hptp : pt M.left.obj ((p.left.app (.mk (op A.U))).toFunctor.obj
        ((A.map.app (.mk (op A.U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))) = (sect aU).1 :=
    (hp aU).symm
  exact stackHom_to_space_eq_of_atlas_pt X A M q p (hptq.trans hptp.symm)

end HodgeAtoms.Stack.StacksBridge
