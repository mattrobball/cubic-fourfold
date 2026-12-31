module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeDiagonalIsomSpace
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- The pseudofunctor `map₂` sends an `eqToHom` 2-morphism to the corresponding `eqToHom` of
functors. -/
@[blueprint "HodgeAtoms.Stack.StacksBridge.gtFiberIso_map₂_eqToHom"]
theorem gtFiberIso_map₂_eqToHom (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (_hS : B.Contains S)
    (𝒳 : StackOver S) {a b : LocallyDiscrete Schemeᵒᵖ} {f g : a ⟶ b} (h : f = g) :
    𝒳.X.toSchPseudofunctor.map₂ (eqToHom h) =
      eqToHom (congrArg 𝒳.X.toSchPseudofunctor.map h) := by
  cases h
  simp

/-- Pseudofunctor unitor coherence at the identity: the inverse `mapId` component followed by
its image under the identity pseudofunctor map and the inverse `mapComp` component is the
inverse `mapId` component followed by the cast along `𝟙 = 𝟙 ≫ 𝟙`. -/
@[blueprint "HodgeAtoms.Stack.StacksBridge.gtFiberIso_hid"]
theorem gtFiberIso_hid (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (η : (𝒳.X.toSchPseudofunctor.map (𝟙 (.mk (op V.left.obj)))).toFunctor ≅
      CategoryTheory.Functor.id _)
    (hη : η = Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj))))
    (Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op V.left.obj))) :
    η.inv.app Z ≫ (𝒳.X.toSchPseudofunctor.map (𝟙 V.left.obj).op.toLoc).toFunctor.map (η.inv.app Z) ≫
      (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp (𝟙 V.left.obj).op.toLoc
        (𝟙 V.left.obj).op.toLoc)).inv.app Z =
    η.inv.app Z ≫ eqToHom (congrArg (fun k : V.left.obj ⟶ V.left.obj =>
      (𝒳.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj Z)
      (Category.id_comp (𝟙 V.left.obj)).symm) := by
  simp [hη, 𝒳.X.toSchPseudofunctor.mapComp_id_left_inv, ← Functor.map_comp,
    Bicategory.Strict.rightUnitor_eqToIso]
  have hmap2 : 𝒳.X.toSchPseudofunctor.map₂
        (𝟙 (𝟙 (⟨op V.left.obj⟩ : LocallyDiscrete Schemeᵒᵖ) ≫
          𝟙 (⟨op V.left.obj⟩ : LocallyDiscrete Schemeᵒᵖ))) =
      𝟙 (𝒳.X.toSchPseudofunctor.map (𝟙 (⟨op V.left.obj⟩ : LocallyDiscrete Schemeᵒᵖ) ≫
        𝟙 (⟨op V.left.obj⟩ : LocallyDiscrete Schemeᵒᵖ))) := by
    simpa using gtFiberIso_map₂_eqToHom B S hS 𝒳 (rfl :
      (𝟙 (⟨op V.left.obj⟩ : LocallyDiscrete Schemeᵒᵖ) ≫
        𝟙 (⟨op V.left.obj⟩ : LocallyDiscrete Schemeᵒᵖ)) =
      (𝟙 (⟨op V.left.obj⟩ : LocallyDiscrete Schemeᵒᵖ) ≫
        𝟙 (⟨op V.left.obj⟩ : LocallyDiscrete Schemeᵒᵖ)))
  simp [hmap2]
  exact Category.comp_id _

/-- The composite of the total-category morphisms with base the identity and fibre components
`i.hom` and `i.inv` (each followed by the inverse `mapId` component) is the identity. -/
@[blueprint "HodgeAtoms.Stack.StacksBridge.gtFiberIso_core"]
theorem gtFiberIso_core (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (η : (𝒳.X.toSchPseudofunctor.map (𝟙 (.mk (op V.left.obj)))).toFunctor ≅
      CategoryTheory.Functor.id (𝒳.X.toSchPseudofunctor.obj (.mk (op V.left.obj))))
    (hη : η = Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj))))
    {X Y : 𝒳.X.toSchPseudofunctor.obj (.mk (op V.left.obj))}
    {hX : 𝒳.str X = V.hom.hom} {hY : 𝒳.str Y = V.hom.hom} (i : X ≅ Y) :
    (⟨𝟙 V, i.hom ≫ η.inv.app Y⟩ :
        ToBigFppfHom (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳)) ≫
      (⟨𝟙 V, i.inv ≫ η.inv.app X⟩ :
        ToBigFppfHom (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳)) =
      𝟙 (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳) := by
  have hidfiber : Pseudofunctor.CoGrothendieck.Hom.fiber (𝟙 (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳)) = η.inv.app X := by
    rw [hη]
    exact toBigFppfHom_id_fiber B S hS _
  calc (⟨𝟙 V, i.hom ≫ η.inv.app Y⟩ :
        ToBigFppfHom (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳)) ≫
      (⟨𝟙 V, i.inv ≫ η.inv.app X⟩ :
        ToBigFppfHom (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳))
    = (⟨(⟨𝟙 V, i.hom ≫ η.inv.app Y⟩ :
        ToBigFppfHom (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳)).base ≫
      (⟨𝟙 V, i.inv ≫ η.inv.app X⟩ :
        ToBigFppfHom (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳)).base,
      (i.hom ≫ η.inv.app Y) ≫
        (𝒳.X.toSchPseudofunctor.map ((⟨𝟙 V, i.hom ≫ η.inv.app Y⟩ : ToBigFppfHom (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳)).base.left.hom).op.toLoc).toFunctor.map (i.inv ≫ η.inv.app X) ≫
        (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp ((⟨𝟙 V, i.inv ≫ η.inv.app X⟩ : ToBigFppfHom (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳)).base.left.hom).op.toLoc ((⟨𝟙 V, i.hom ≫ η.inv.app Y⟩ : ToBigFppfHom (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳)).base.left.hom).op.toLoc)).inv.app X⟩ :
        ToBigFppfHom (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳)) :=
      (toBigFppfHom_comp_fiber B S hS
        (⟨𝟙 V, i.hom ≫ η.inv.app Y⟩ :
          ToBigFppfHom (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳))
        (⟨𝟙 V, i.inv ≫ η.inv.app X⟩ :
          ToBigFppfHom (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳))).symm
  _ = 𝟙 (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳) := by
      refine ToBigFppfHom.ext (Category.id_comp (𝟙 V)) ?_
      dsimp only
      rw [hidfiber, Functor.map_comp]
      calc (i.hom ≫ η.inv.app Y) ≫
            ((𝒳.X.toSchPseudofunctor.map (𝟙 V.left.obj).op.toLoc).toFunctor.map i.inv ≫
              (𝒳.X.toSchPseudofunctor.map (𝟙 V.left.obj).op.toLoc).toFunctor.map (η.inv.app X)) ≫
            (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp (𝟙 V.left.obj).op.toLoc
              (𝟙 V.left.obj).op.toLoc)).inv.app X
          = i.hom ≫ (η.inv.app Y ≫
              (𝒳.X.toSchPseudofunctor.map (𝟙 V.left.obj).op.toLoc).toFunctor.map i.inv) ≫
              ((𝒳.X.toSchPseudofunctor.map (𝟙 V.left.obj).op.toLoc).toFunctor.map (η.inv.app X) ≫
                (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp (𝟙 V.left.obj).op.toLoc
                  (𝟙 V.left.obj).op.toLoc)).inv.app X) := by
            simp only [Category.assoc]
        _ = i.hom ≫ ((𝟭 (𝒳.X.toSchPseudofunctor.obj (.mk (op V.left.obj)))).map i.inv ≫
              η.inv.app X) ≫
              ((𝒳.X.toSchPseudofunctor.map (𝟙 V.left.obj).op.toLoc).toFunctor.map (η.inv.app X) ≫
                (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp (𝟙 V.left.obj).op.toLoc
                  (𝟙 V.left.obj).op.toLoc)).inv.app X) := by
            rw [show η.inv.app Y ≫
                (𝒳.X.toSchPseudofunctor.map (𝟙 V.left.obj).op.toLoc).toFunctor.map i.inv =
                (𝟭 (𝒳.X.toSchPseudofunctor.obj (.mk (op V.left.obj)))).map i.inv ≫
                  η.inv.app X from (η.inv.naturality i.inv).symm]
        _ = η.inv.app X ≫ eqToHom (congrArg (fun k : V.left.obj ⟶ V.left.obj =>
              (𝒳.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj X)
              (Category.id_comp (𝟙 V.left.obj)).symm) := by
            simp only [Functor.id_map, ← Category.assoc]
            rw [show i.hom ≫ i.inv = 𝟙 X from Iso.hom_inv_id i]
            simp only [Category.id_comp, Category.assoc]
            exact gtFiberIso_hid B S hS 𝒳 V η hη X

/-- The image under `Gt` of a total-category morphism with base the identity and fibre
component `g` followed by the inverse `mapId` component lifts the identity of `V` in the
projection fibration. -/
@[blueprint "HodgeAtoms.Stack.StacksBridge.gtFiberIso_hLift"]
theorem gtFiberIso_hLift (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (η : (𝒳.X.toSchPseudofunctor.map (𝟙 (.mk (op V.left.obj)))).toFunctor ≅
      CategoryTheory.Functor.id (𝒳.X.toSchPseudofunctor.obj (.mk (op V.left.obj))))
    {X Y : 𝒳.X.toSchPseudofunctor.obj (.mk (op V.left.obj))}
    {hX : 𝒳.str X = V.hom.hom} {hY : 𝒳.str Y = V.hom.hom} (g : X ⟶ Y) :
    (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 V)
      ((toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
        (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳)) ≫
          (⟨𝟙 V, g ≫ η.inv.app Y⟩ :
            ToBigFppfHom (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳)) ≫
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳)).symm)) := by
  have hp : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (toCatFiberedInGroupoids B S hS 𝒳).val.p) :=
    (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids
  haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsFibered := hp.isFibered
  set Gt := toCatFiberedInGroupoidsToObj B S hS 𝒳 with hGtdef
  apply CategoryTheory.IsHomLift.of_fac' _ _ _
    (toCatFiberedInGroupoids_p_obj B S hS (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳))
    (toCatFiberedInGroupoids_p_obj B S hS (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳))
  have hmapEqProj : ∀ {X' Y' : ToBigFppfObj B S hS 𝒳} (h : X' = Y'),
        (toBigFppfProj B S hS 𝒳).map (eqToHom h) =
          eqToHom (congrArg (toBigFppfProj B S hS 𝒳).obj h) := by
      intro X' Y' h
      cases h
      simp
  have h1 : (Gt ⋙ toBigFppfProj B S hS 𝒳).map
        (Gt.preimage (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳)) ≫
          (⟨𝟙 V, g ≫ η.inv.app Y⟩ :
            ToBigFppfHom (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳)) ≫
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳)).symm)) =
      eqToHom (congrArg (toBigFppfProj B S hS 𝒳).obj
        (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳))) ≫
        eqToHom (toBigFppfProj_obj B S hS 𝒳 (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳)) ≫ 𝟙 V ≫
        eqToHom (toBigFppfProj_obj B S hS 𝒳 (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳)).symm ≫
        eqToHom (congrArg (toBigFppfProj B S hS 𝒳).obj
          (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳)).symm) := by
    show (toBigFppfProj B S hS 𝒳).map (Gt.map (Gt.preimage _)) = _
    rw [show Gt.map (Gt.preimage _) = _ from Gt.map_preimage _]
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    simp only [hmapEqProj, toBigFppfProj_map, CategoryTheory.Category.assoc,
      CategoryTheory.eqToHom_trans]
  have hnat := (eqToHom (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳).symm).naturality
    (Gt.preimage (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳)) ≫
      (⟨𝟙 V, g ≫ η.inv.app Y⟩ :
        ToBigFppfHom (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳)) ≫
      eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳)).symm))
  simp only [CategoryTheory.eqToHom_app] at hnat
  have h2 : (toCatFiberedInGroupoids B S hS 𝒳).val.p.map
        (Gt.preimage (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳)) ≫
          (⟨𝟙 V, g ≫ η.inv.app Y⟩ :
            ToBigFppfHom (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳)) ≫
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳)).symm)) ≫
        eqToHom (Functor.congr_obj (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳).symm
          (toCatFiberedInGroupoidsObj B S hS (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳))) =
      eqToHom (toCatFiberedInGroupoids_p_obj B S hS (⟨⟨V, X⟩, hX⟩ : ToBigFppfObj B S hS 𝒳)) ≫ 𝟙 V ≫
        eqToHom (toCatFiberedInGroupoids_p_obj B S hS (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳)).symm ≫
        eqToHom (Functor.congr_obj (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳).symm
          (toCatFiberedInGroupoidsObj B S hS (⟨⟨V, Y⟩, hY⟩ : ToBigFppfObj B S hS 𝒳))) := by
    rw [hnat, h1]
    simp [CategoryTheory.Category.assoc, CategoryTheory.eqToHom_trans,
      ← CategoryTheory.Functor.comp_obj, toCatFiberedInGroupoidsToObj_comp_proj,
      toCatFiberedInGroupoids_p_obj, toBigFppfProj_obj]
  exact (cancel_mono _).mp h2

/-- Inverse transport along `R.equiv` meets the fibre-classification: the composite of
the transported fibre isomorphisms is the identity. -/
@[blueprint "HodgeAtoms.Stack.StacksBridge.gtFiberIso_hom_inv"]
theorem gtFiberIso_hom_inv (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (η : (𝒳.X.toSchPseudofunctor.map (𝟙 (.mk (op V.left.obj)))).toFunctor ≅
      CategoryTheory.Functor.id (𝒳.X.toSchPseudofunctor.obj (.mk (op V.left.obj))))
    (hη : η = Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj))))
    {A1 A2 : 𝒳.X.toSchPseudofunctor.obj (.mk (op V.left.obj))}
    {h1 : 𝒳.str A1 = V.hom.hom} {h2 : 𝒳.str A2 = V.hom.hom}
    {X1 : ToBigFppfHom (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A2⟩, h2⟩ : ToBigFppfObj B S hS 𝒳)}
    {X2 : ToBigFppfHom (⟨⟨V, A2⟩, h2⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳)}
    {i1 : A1 ⟶ A2} {i2 : A2 ⟶ A1}
    (hbase1 : X1.base = 𝟙 V) (hbase2 : X2.base = 𝟙 V)
    (heq1 : X1 = ⟨𝟙 V, i1 ≫ η.inv.app A2⟩) (heq2 : X2 = ⟨𝟙 V, i2 ≫ η.inv.app A1⟩)
    (hcomp : X1 ≫ X2 = 𝟙 (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳)) :
    i1 ≫ i2 = 𝟙 A1 := by
  have comp_base : ∀ {a b c : ToBigFppfObj B S hS 𝒳} (f : ToBigFppfHom a b) (g : ToBigFppfHom b c),
      Pseudofunctor.CoGrothendieck.Hom.base (@CategoryTheory.CategoryStruct.comp (ToBigFppfObj B S hS 𝒳)
        (inferInstanceAs (CategoryTheory.CategoryStruct (ToBigFppfObj B S hS 𝒳))) a b c f g) =
        f.base ≫ g.base :=
    fun f g => congrArg Pseudofunctor.CoGrothendieck.Hom.base (toBigFppfHom_comp_fiber B S hS f g).symm
  have hcastcancel : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (p : X = Y) (q : Y = X),
    eqToHom p ≫ eqToHom q = 𝟙 X := by
    intro X Y p q
    rw [eqToHom_trans]
    exact eqToHom_refl _ _
  have hidfiberA1 : Pseudofunctor.CoGrothendieck.Hom.fiber (𝟙 (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳)) = η.inv.app A1 := by
    rw [hη]
    exact toBigFppfHom_id_fiber B S hS _
  have hxy' : (⟨𝟙 V, i1 ≫ η.inv.app A2⟩ : ToBigFppfHom (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A2⟩, h2⟩ : ToBigFppfObj B S hS 𝒳)) ≫ (⟨𝟙 V, i2 ≫ η.inv.app A1⟩ : ToBigFppfHom (⟨⟨V, A2⟩, h2⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳)) = 𝟙 (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) := by
    rw [← heq1, ← heq2]
    exact hcomp
  set φc : ToBigFppfHom (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) :=
      @CategoryTheory.CategoryStruct.comp (ToBigFppfObj B S hS 𝒳) (inferInstanceAs (CategoryTheory.CategoryStruct (ToBigFppfObj B S hS 𝒳))) (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A2⟩, h2⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) (⟨𝟙 V, i1 ≫ η.inv.app A2⟩ : ToBigFppfHom (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A2⟩, h2⟩ : ToBigFppfObj B S hS 𝒳)) (⟨𝟙 V, i2 ≫ η.inv.app A1⟩ : ToBigFppfHom (⟨⟨V, A2⟩, h2⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳)) with hφcdef
  have hcompbase : φc.base = 𝟙 V := by
    rw [hφcdef, comp_base]
    exact Category.id_comp _
  have hsub : (⟨φc, hcompbase⟩ : {φ : ToBigFppfHom (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) // φ.base = 𝟙 V}) =
        ⟨𝟙 (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳), by
          have hb := congrArg Pseudofunctor.CoGrothendieck.Hom.base hxy'
          rw [hφcdef, comp_base] at hb
          exact hb.symm.trans (Category.id_comp _)⟩ := by
    apply Subtype.ext
    exact hxy'
  have hfib := congrArg (fun φ : {φ : ToBigFppfHom (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) // φ.base = 𝟙 V} =>
          φ.val.fiber ≫ eqToHom (congrArg (fun k : V ⟶ V =>
            (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A1) φ.property)) hsub
  set φ0 : ToBigFppfHom (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) :=
      ⟨((⟨𝟙 V, i1 ≫ η.inv.app A2⟩ : ToBigFppfHom (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A2⟩, h2⟩ : ToBigFppfObj B S hS 𝒳))).base ≫ ((⟨𝟙 V, i2 ≫ η.inv.app A1⟩ : ToBigFppfHom (⟨⟨V, A2⟩, h2⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳))).base, (i1 ≫ η.inv.app A2) ≫
        (𝒳.X.toSchPseudofunctor.map (((⟨𝟙 V, i1 ≫ η.inv.app A2⟩ : ToBigFppfHom (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A2⟩, h2⟩ : ToBigFppfObj B S hS 𝒳))).base.left.hom.op.toLoc)).toFunctor.map (i2 ≫ η.inv.app A1) ≫
        (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp (((⟨𝟙 V, i2 ≫ η.inv.app A1⟩ : ToBigFppfHom (⟨⟨V, A2⟩, h2⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳))).base.left.hom.op.toLoc)
          (((⟨𝟙 V, i1 ≫ η.inv.app A2⟩ : ToBigFppfHom (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A2⟩, h2⟩ : ToBigFppfObj B S hS 𝒳))).base.left.hom.op.toLoc))).inv.app A1⟩ with hφ0def
  have hsub2 : (⟨φc, hcompbase⟩ : {φ : ToBigFppfHom (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) // φ.base = 𝟙 V}) =
        ⟨φ0, by exact Category.id_comp _⟩ :=
      Subtype.ext (toBigFppfHom_comp_fiber B S hS (⟨𝟙 V, i1 ≫ η.inv.app A2⟩ : ToBigFppfHom (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A2⟩, h2⟩ : ToBigFppfObj B S hS 𝒳)) (⟨𝟙 V, i2 ≫ η.inv.app A1⟩ : ToBigFppfHom (⟨⟨V, A2⟩, h2⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳))).symm
  have hfib2 := congrArg (fun φ : {φ : ToBigFppfHom (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) // φ.base = 𝟙 V} =>
          φ.val.fiber ≫ eqToHom (congrArg (fun k : V ⟶ V =>
            (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A1) φ.property)) hsub2
  simp only [hφ0def] at hfib2
  have h3eq := hfib2.symm.trans hfib
  simp only [hidfiberA1] at h3eq
  have h3 : i1 ≫ i2 ≫ (η.inv.app A1 ≫ eqToHom (congrArg (fun k : V.left.obj ⟶ V.left.obj => (𝒳.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj A1) (Category.id_comp (𝟙 V.left.obj)).symm)) =
      η.inv.app A1 ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A1) (Category.id_comp (𝟙 V))) := by
    have h3eq' : φ0.fiber ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A1) (Category.id_comp (𝟙 V))) = η.inv.app A1 ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A1) (Category.id_comp (𝟙 V))) := h3eq
    conv_rhs => rw [← h3eq']
    rw [← gtFiberIso_hid B S hS 𝒳 V η hη A1]
    show i1 ≫ i2 ≫ (η.inv.app A1 ≫ (𝒳.X.toSchPseudofunctor.map (𝟙 V.left.obj).op.toLoc).toFunctor.map (η.inv.app A1) ≫
        (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp (𝟙 V.left.obj).op.toLoc
          (𝟙 V.left.obj).op.toLoc)).inv.app A1) =
      ((i1 ≫ η.inv.app A2) ≫ (𝒳.X.toSchPseudofunctor.map (((⟨𝟙 V, i1 ≫ η.inv.app A2⟩ : ToBigFppfHom (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A2⟩, h2⟩ : ToBigFppfObj B S hS 𝒳))).base.left.hom.op.toLoc)).toFunctor.map (i2 ≫ η.inv.app A1) ≫
        (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp (((⟨𝟙 V, i2 ≫ η.inv.app A1⟩ : ToBigFppfHom (⟨⟨V, A2⟩, h2⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳))).base.left.hom.op.toLoc) (((⟨𝟙 V, i1 ≫ η.inv.app A2⟩ : ToBigFppfHom (⟨⟨V, A1⟩, h1⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A2⟩, h2⟩ : ToBigFppfObj B S hS 𝒳))).base.left.hom.op.toLoc))).inv.app A1) ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A1) (Category.id_comp (𝟙 V)))
    have hnorm : (Over.Hom.left (𝟙 V)).hom.op.toLoc =
        (𝟙 (⟨op V.left.obj⟩ : LocallyDiscrete Schemeᵒᵖ)) := rfl
    have hnorm2 : (𝟙 V.left.obj).op.toLoc =
        (𝟙 (⟨op V.left.obj⟩ : LocallyDiscrete Schemeᵒᵖ)) := rfl
    have heq : (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A1) (Category.id_comp (𝟙 V))) = rfl := Subsingleton.elim _ _
    have hnatA : i2 ≫ η.inv.app A1 ≫ ((𝒳.X.toSchPseudofunctor.map (𝟙 V.left.obj).op.toLoc).toFunctor.map (η.inv.app A1) ≫ (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp (𝟙 V.left.obj).op.toLoc (𝟙 V.left.obj).op.toLoc)).inv.app A1) =
        η.inv.app A2 ≫ ((𝒳.X.toSchPseudofunctor.map (Over.Hom.left (𝟙 V)).hom.op.toLoc).toFunctor.map i2 ≫ ((𝒳.X.toSchPseudofunctor.map (Over.Hom.left (𝟙 V)).hom.op.toLoc).toFunctor.map (η.inv.app A1) ≫ (Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapComp (Over.Hom.left (𝟙 V)).hom.op.toLoc (Over.Hom.left (𝟙 V)).hom.op.toLoc)).inv.app A1)) := η.inv.naturality_assoc i2 _
    simp only [Category.assoc, Functor.map_comp, heq, eqToHom_refl, Category.comp_id]
    exact congrArg (fun t => i1 ≫ t) hnatA
  calc i1 ≫ i2
    = (i1 ≫ i2 ≫ (η.inv.app A1 ≫ (eqToHom (congrArg (fun k : V.left.obj ⟶ V.left.obj => (𝒳.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj A1) (Category.id_comp (𝟙 V.left.obj)).symm) ≫ eqToHom ((congrArg (fun k : V.left.obj ⟶ V.left.obj => (𝒳.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj A1) (Category.id_comp (𝟙 V.left.obj)).symm).symm)) ≫ η.hom.app A1)) := by
        simp [Category.assoc, hcastcancel]
  _ = (η.inv.app A1 ≫ (eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A1) (Category.id_comp (𝟙 V))) ≫ eqToHom ((congrArg (fun k : V.left.obj ⟶ V.left.obj => (𝒳.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj A1) (Category.id_comp (𝟙 V.left.obj)).symm).symm)) ≫ η.hom.app A1) := by
        have h4 := congrArg (· ≫ (eqToHom ((congrArg (fun k : V.left.obj ⟶ V.left.obj => (𝒳.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj A1) (Category.id_comp (𝟙 V.left.obj)).symm).symm) ≫ η.hom.app A1)) h3
        simpa only [Category.assoc] using h4
  _ = 𝟙 A1 := by
        simp [Category.assoc, hcastcancel]



/-- Conversely, morphisms in the total category over the identity between the objects
determined by `A, B'`, inverse to each other, come from an isomorphism `A ≅ B'`. -/
@[blueprint "HodgeAtoms.Stack.StacksBridge.gtFiberIso_to_iso"]
theorem gtFiberIso_to_iso (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (A B' : 𝒳.X.toSchPseudofunctor.obj (.mk (op V.left.obj)))
    (hA : 𝒳.str A = V.hom.hom) (hB : 𝒳.str B' = V.hom.hom)
    (φ : toCatFiberedInGroupoidsObj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳) ⟶
      toCatFiberedInGroupoidsObj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳))
    (ψ : toCatFiberedInGroupoidsObj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳) ⟶
      toCatFiberedInGroupoidsObj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳))
    (hφ : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 V) φ)
    (hψ : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 V) ψ)
    (hcomp1 : φ ≫ ψ = 𝟙 _) (hcomp2 : ψ ≫ φ = 𝟙 _) :
    ∃ i : A ≅ B',
    φ = (toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
        (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)) ≫
          (⟨𝟙 V, i.hom ≫ (Cat.Hom.toNatIso
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj)))).inv.app B'⟩ :
            ToBigFppfHom (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)) ≫
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)).symm) ∧
    ψ = (toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
        (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)) ≫
          (⟨𝟙 V, i.inv ≫ (Cat.Hom.toNatIso
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj)))).inv.app A⟩ :
            ToBigFppfHom (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)) ≫
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)).symm) := by
  have hp : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (toCatFiberedInGroupoids B S hS 𝒳).val.p) :=
    (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids
  haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsFibered := hp.isFibered
  set Gt := toCatFiberedInGroupoidsToObj B S hS 𝒳 with hGtdef
  set η := Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj))) with hηdef
  have hcancel : ∀ {a b : ToBigFppfObj B S hS 𝒳} (h : a = b),
      eqToHom h.symm ≫ eqToHom h = 𝟙 b := by
    intro a b h
    cases h
    simp
  have hcancel2 : ∀ {a b : ToBigFppfObj B S hS 𝒳} (h : a = b),
      eqToHom h ≫ eqToHom h.symm = 𝟙 a := by
    intro a b h
    cases h
    simp
  have hcastcancel : ∀ {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS} (p : X = Y) (q : Y = X),
      eqToHom p ≫ eqToHom q = 𝟙 X := by
    intro X Y p q
    rw [eqToHom_trans]
    exact eqToHom_refl _ _
  set oA := toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳) with hoA
  set oB := toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳) with hoB
  set X' := eqToHom oA.symm ≫ Gt.map φ ≫ eqToHom oB with hX'def
  set Y' := eqToHom oB.symm ≫ Gt.map ψ ≫ eqToHom oA with hY'def
  have comp_base : ∀ {a b c : ToBigFppfObj B S hS 𝒳} (f : ToBigFppfHom a b) (g : ToBigFppfHom b c),
      Pseudofunctor.CoGrothendieck.Hom.base (@CategoryTheory.CategoryStruct.comp (ToBigFppfObj B S hS 𝒳)
        (inferInstanceAs (CategoryTheory.CategoryStruct (ToBigFppfObj B S hS 𝒳))) a b c f g) =
        f.base ≫ g.base :=
    fun f g => congrArg Pseudofunctor.CoGrothendieck.Hom.base (toBigFppfHom_comp_fiber B S hS f g).symm
  have hbaseGtφ : (Gt.map φ).base =
      eqToHom (congrArg (·.base) (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳))) ≫
        𝟙 (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳).base ≫
        eqToHom ((CategoryTheory.IsHomLift.codomain_eq
          ((toCatFiberedInGroupoids B S hS 𝒳).val.p) (𝟙 (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳).base) φ).symm.trans
          ((toCatFiberedInGroupoids_p_obj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)).trans
            (congrArg (·.base) (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳))).symm)) :=
    toCatFiberedInGroupoidsToObj_base_of_isHomLift B S hS 𝒳 (θ := φ)
      (a := (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)) (b := (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳))
  have hbaseGtψ : (Gt.map ψ).base =
      eqToHom (congrArg (·.base) (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳))) ≫
        𝟙 (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳).base ≫
        eqToHom ((CategoryTheory.IsHomLift.codomain_eq
          ((toCatFiberedInGroupoids B S hS 𝒳).val.p) (𝟙 (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳).base) ψ).symm.trans
          ((toCatFiberedInGroupoids_p_obj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)).trans
            (congrArg (·.base) (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳))).symm)) :=
    toCatFiberedInGroupoidsToObj_base_of_isHomLift B S hS 𝒳 (θ := ψ)
      (a := (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)) (b := (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳))
  have hbaseX' : X'.base = 𝟙 V := by
    calc X'.base = (eqToHom oA.symm).base ≫ (Gt.map φ).base ≫ (eqToHom oB).base := by
          rw [hX'def, comp_base, comp_base]
      _ = 𝟙 V := by
          rw [toBigFppfHom_eqToHom_base, toBigFppfHom_eqToHom_base, hbaseGtφ]
          simp [eqToHom_trans]
  have hbaseY' : Y'.base = 𝟙 V := by
    calc Y'.base = (eqToHom oB.symm).base ≫ (Gt.map ψ).base ≫ (eqToHom oA).base := by
          rw [hY'def, comp_base, comp_base]
      _ = 𝟙 V := by
          rw [toBigFppfHom_eqToHom_base, toBigFppfHom_eqToHom_base, hbaseGtψ]
          simp [eqToHom_trans]
  set iHom := X'.fiber ≫ eqToHom (congrArg (fun k : V ⟶ V =>
    (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX') ≫ η.hom.app B' with hiHomdef
  set iInv := Y'.fiber ≫ eqToHom (congrArg (fun k : V ⟶ V =>
    (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY') ≫ η.hom.app A with hiInvdef
  have hηhom_inv : ∀ (Z : 𝒳.X.toSchPseudofunctor.obj (.mk (op V.left.obj))),
      η.hom.app Z ≫ η.inv.app Z = 𝟙 _ := by
    intro Z
    have h := congrArg (fun α : _ => α.app Z) (Iso.hom_inv_id η)
    simpa using h
  have hX'eq : X' = ⟨𝟙 V, iHom ≫ η.inv.app B'⟩ := by
    refine ToBigFppfHom.ext hbaseX' ?_
    dsimp only
    rw [hiHomdef]
    calc X'.fiber = X'.fiber ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX') ≫
          (η.hom.app B' ≫ η.inv.app B') ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX').symm := by
          simp [hηhom_inv, eqToHom_trans] <;> try exact (Category.comp_id _).symm
      _ = ((X'.fiber ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX') ≫ η.hom.app B') ≫ η.inv.app B') ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX').symm := by
          calc X'.fiber ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX') ≫ (η.hom.app B' ≫ η.inv.app B') ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX').symm
              = X'.fiber ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX') ≫ (η.hom.app B' ≫ (η.inv.app B' ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX').symm)) := by
                rw [Category.assoc]
            _ = X'.fiber ≫ ((eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX') ≫ η.hom.app B') ≫ (η.inv.app B' ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX').symm)) := by
                rw [← Category.assoc (eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX')) (η.hom.app B') (η.inv.app B' ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX').symm)]
            _ = (X'.fiber ≫ (eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX') ≫ η.hom.app B')) ≫ (η.inv.app B' ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX').symm) := by
                rw [← Category.assoc (X'.fiber) (eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX') ≫ η.hom.app B') (η.inv.app B' ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX').symm)]
            _ = ((X'.fiber ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX') ≫ η.hom.app B') ≫ η.inv.app B') ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX').symm := by
                rw [Category.assoc (f := (X'.fiber ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX') ≫ η.hom.app B')) (g := η.inv.app B') (h := eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj B') hbaseX').symm)]
  have hY'eq : Y' = ⟨𝟙 V, iInv ≫ η.inv.app A⟩ := by
    refine ToBigFppfHom.ext hbaseY' ?_
    dsimp only
    rw [hiInvdef]
    calc Y'.fiber = Y'.fiber ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY') ≫
          (η.hom.app A ≫ η.inv.app A) ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY').symm := by
          simp [hηhom_inv, eqToHom_trans] <;> try exact (Category.comp_id _).symm
      _ = ((Y'.fiber ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY') ≫ η.hom.app A) ≫ η.inv.app A) ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY').symm := by
          calc Y'.fiber ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY') ≫ (η.hom.app A ≫ η.inv.app A) ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY').symm
              = Y'.fiber ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY') ≫ (η.hom.app A ≫ (η.inv.app A ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY').symm)) := by
                rw [Category.assoc]
            _ = Y'.fiber ≫ ((eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY') ≫ η.hom.app A) ≫ (η.inv.app A ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY').symm)) := by
                rw [← Category.assoc (eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY')) (η.hom.app A) (η.inv.app A ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY').symm)]
            _ = (Y'.fiber ≫ (eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY') ≫ η.hom.app A)) ≫ (η.inv.app A ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY').symm) := by
                rw [← Category.assoc (Y'.fiber) (eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY') ≫ η.hom.app A) (η.inv.app A ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY').symm)]
            _ = ((Y'.fiber ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY') ≫ η.hom.app A) ≫ η.inv.app A) ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY').symm := by
                rw [Category.assoc (f := (Y'.fiber ≫ eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY') ≫ η.hom.app A)) (g := η.inv.app A) (h := eqToHom (congrArg (fun k : V ⟶ V => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj A) hbaseY').symm)]
  have hXY : X' ≫ Y' = 𝟙 (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳) := by
    simp [hX'def, hY'def, Category.assoc,
      ← Category.assoc (Gt.map φ) (Gt.map ψ) (eqToHom oA), ← Functor.map_comp, hcomp1, hcancel, hcancel2]
  have hYX : Y' ≫ X' = 𝟙 (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳) := by
    simp [hX'def, hY'def, Category.assoc,
      ← Category.assoc (Gt.map ψ) (Gt.map φ) (eqToHom oB), ← Functor.map_comp, hcomp2, hcancel, hcancel2]
  have hidfiberA : Pseudofunctor.CoGrothendieck.Hom.fiber (𝟙 (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)) = η.inv.app A := by
    rw [hηdef]
    exact toBigFppfHom_id_fiber B S hS _
  have hidfiberB : Pseudofunctor.CoGrothendieck.Hom.fiber (𝟙 (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)) = η.inv.app B' := by
    rw [hηdef]
    exact toBigFppfHom_id_fiber B S hS _
  have hleft : ∀ (a : ToBigFppfObj B S hS 𝒳),
      ((𝟙 a : ToBigFppfHom a a).base).left.hom = 𝟙 a.base.left.obj := fun a => rfl
  have hom_inv : iHom ≫ iInv = 𝟙 A :=
    gtFiberIso_hom_inv B S hS 𝒳 V η hηdef hbaseX' hbaseY' hX'eq hY'eq hXY
  have inv_hom : iInv ≫ iHom = 𝟙 B' :=
    gtFiberIso_hom_inv B S hS 𝒳 V η hηdef hbaseY' hbaseX' hY'eq hX'eq hYX
  refine ⟨⟨iHom, iInv, hom_inv, inv_hom⟩, ?_, ?_⟩
  · apply Gt.map_injective
    rw [Gt.map_preimage, ← hX'eq]
    calc Gt.map φ = eqToHom oA ≫ eqToHom oA.symm ≫ Gt.map φ ≫ eqToHom oB ≫ eqToHom oB.symm := by
          simp [Category.assoc, hcancel, hcancel2]
      _ = eqToHom oA ≫ (eqToHom oA.symm ≫ Gt.map φ ≫ eqToHom oB) ≫ eqToHom oB.symm := by
          simp only [Category.assoc]
      _ = eqToHom oA ≫ X' ≫ eqToHom oB.symm := rfl
  · apply Gt.map_injective
    rw [Gt.map_preimage, ← hY'eq]
    calc Gt.map ψ = eqToHom oB ≫ eqToHom oB.symm ≫ Gt.map ψ ≫ eqToHom oA ≫ eqToHom oA.symm := by
          simp [Category.assoc, hcancel, hcancel2]
      _ = eqToHom oB ≫ (eqToHom oB.symm ≫ Gt.map ψ ≫ eqToHom oA) ≫ eqToHom oA.symm := by
          simp only [Category.assoc]
      _ = eqToHom oB ≫ Y' ≫ eqToHom oA.symm := rfl

/-- A fibre isomorphism between the objects of the projection fibration determined by two
objects `A, B'` of the fibre of `𝒳` over `V` corresponds to an isomorphism `A ≅ B'` in that
fibre: the fibre isomorphism is the image under `Gt` of the morphism of `ToBigFppfHom` with
base the identity and fibre component `i.hom` followed by the `mapId` isomorphism. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_isom_points.gt_fiber_iso"]
theorem gt_fiberIso_iff (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (A B' : 𝒳.X.toSchPseudofunctor.obj (.mk (op V.left.obj)))
    (hA : 𝒳.str A = V.hom.hom) (hB : 𝒳.str B' = V.hom.hom) :
    (∀ i : A ≅ B', ∃ (φ : toCatFiberedInGroupoidsObj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳) ⟶
        toCatFiberedInGroupoidsObj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳))
      (ψ : toCatFiberedInGroupoidsObj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳) ⟶
        toCatFiberedInGroupoidsObj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)),
      φ ≫ ψ = 𝟙 _ ∧ ψ ≫ φ = 𝟙 _ ∧
      (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 V) φ ∧
      (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 V) ψ ∧
      φ = (toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
          (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            (⟨𝟙 V, i.hom ≫ (Cat.Hom.toNatIso
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj)))).inv.app B'⟩ :
              ToBigFppfHom (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)).symm) ∧
      ψ = (toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
          (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            (⟨𝟙 V, i.inv ≫ (Cat.Hom.toNatIso
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj)))).inv.app A⟩ :
              ToBigFppfHom (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)).symm)) ∧
    (∀ (φ : toCatFiberedInGroupoidsObj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳) ⟶
        toCatFiberedInGroupoidsObj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳))
      (ψ : toCatFiberedInGroupoidsObj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳) ⟶
        toCatFiberedInGroupoidsObj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)),
      (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 V) φ →
      (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 V) ψ →
      φ ≫ ψ = 𝟙 _ → ψ ≫ φ = 𝟙 _ →
      ∃ i : A ≅ B',
      φ = (toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
          (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            (⟨𝟙 V, i.hom ≫ (Cat.Hom.toNatIso
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj)))).inv.app B'⟩ :
              ToBigFppfHom (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)).symm) ∧
      ψ = (toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
          (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            (⟨𝟙 V, i.inv ≫ (Cat.Hom.toNatIso
              (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj)))).inv.app A⟩ :
              ToBigFppfHom (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)) ≫
            eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)).symm)) := by
  have hp : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (toCatFiberedInGroupoids B S hS 𝒳).val.p) :=
    (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids
  haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsFibered := hp.isFibered
  set Gt := toCatFiberedInGroupoidsToObj B S hS 𝒳 with hGtdef
  set η := Cat.Hom.toNatIso (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj))) with hηdef
  have hcancel : ∀ {a b : ToBigFppfObj B S hS 𝒳} (h : a = b),
      eqToHom h.symm ≫ eqToHom h = 𝟙 b := by
    intro a b h
    cases h
    simp
  have hcancel2 : ∀ {a b : ToBigFppfObj B S hS 𝒳} (h : a = b),
      eqToHom h ≫ eqToHom h.symm = 𝟙 a := by
    intro a b h
    cases h
    simp
  constructor
  · intro i
    refine ⟨Gt.preimage (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)) ≫
        (⟨𝟙 V, i.hom ≫ η.inv.app B'⟩ :
          ToBigFppfHom (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)) ≫
        eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)).symm),
      Gt.preimage (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)) ≫
        (⟨𝟙 V, i.inv ≫ η.inv.app A⟩ :
          ToBigFppfHom (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)) ≫
        eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)).symm),
      ?_, ?_, gtFiberIso_hLift B S hS 𝒳 V η i.hom, gtFiberIso_hLift B S hS 𝒳 V η i.inv, rfl, rfl⟩
    · apply Gt.map_injective
      rw [Functor.map_comp, Gt.map_preimage, Gt.map_preimage,
        show Gt.map (𝟙 _) = 𝟙 _ from Gt.map_id _]
      simp [Category.assoc]
      rw [← Category.assoc
          (⟨𝟙 V, i.hom ≫ η.inv.app B'⟩ :
            ToBigFppfHom (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳))
          (⟨𝟙 V, i.inv ≫ η.inv.app A⟩ :
            ToBigFppfHom (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳))
          (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)).symm),
        gtFiberIso_core B S hS 𝒳 V η rfl i]
      simp only [Category.id_comp, hcancel2]
    · apply Gt.map_injective
      rw [Functor.map_comp, Gt.map_preimage, Gt.map_preimage,
        show Gt.map (𝟙 _) = 𝟙 _ from Gt.map_id _]
      simp [Category.assoc]
      rw [← Category.assoc
          (⟨𝟙 V, i.inv ≫ η.inv.app A⟩ :
            ToBigFppfHom (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳))
          (⟨𝟙 V, i.hom ≫ η.inv.app B'⟩ :
            ToBigFppfHom (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳))
          (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)).symm),
        show (⟨𝟙 V, i.inv ≫ η.inv.app A⟩ :
            ToBigFppfHom (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)) ≫
          (⟨𝟙 V, i.hom ≫ η.inv.app B'⟩ :
            ToBigFppfHom (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)) =
          𝟙 (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳) from gtFiberIso_core B S hS 𝒳 V η rfl i.symm]
      simp only [Category.id_comp, hcancel2]
  · exact gtFiberIso_to_iso B S hS 𝒳 V A B' hA hB

end HodgeAtoms.Stack.StacksBridge

