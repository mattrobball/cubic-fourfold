module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_isom_points_gt_fiber_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_isom_points_equiv_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeDiagonalIsomSpace
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

variable {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {𝒳 : StackOver S}
  {U : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
  {a b : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X}

/-- Equality of the transported total-category morphisms built from two fibre isomorphisms
`i₁ i₂ : A ≅ B'` over `V` (via `⟨𝟙 V, i.hom ≫ (mapId …).inv.app B'⟩`) implies `i₁ = i₂`. -/
theorem fiberIso_unique {V : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    {A B' : 𝒳.X.toSchPseudofunctor.obj (.mk (op V.left.obj))}
    {hA : 𝒳.str A = V.hom.hom} {hB : 𝒳.str B' = V.hom.hom} {i₁ i₂ : A ≅ B'}
    (h : (toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
        (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)) ≫
          (⟨𝟙 V, i₁.hom ≫ (Cat.Hom.toNatIso
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj)))).inv.app B'⟩ :
            ToBigFppfHom (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)) ≫
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)).symm) =
      (toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
        (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳)) ≫
          (⟨𝟙 V, i₂.hom ≫ (Cat.Hom.toNatIso
            (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj)))).inv.app B'⟩ :
            ToBigFppfHom (⟨⟨V, A⟩, hA⟩ : ToBigFppfObj B S hS 𝒳) (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)) ≫
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS (⟨⟨V, B'⟩, hB⟩ : ToBigFppfObj B S hS 𝒳)).symm)) :
    i₁ = i₂ := by
  have h2 := congrArg (toCatFiberedInGroupoidsToObj B S hS 𝒳).map h
  rw [Functor.map_preimage, Functor.map_preimage] at h2
  have h3 := (cancel_mono _).mp ((cancel_epi _).mp h2)
  have hhom : i₁.hom ≫ (Cat.Hom.toNatIso
        (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj)))).inv.app B' =
      i₂.hom ≫ (Cat.Hom.toNatIso
        (𝒳.X.toSchPseudofunctor.mapId (.mk (op V.left.obj)))).inv.app B' := by
    injection h3 with hb hf
  have hhom_eq : i₁.hom = i₂.hom := (cancel_mono _).mp hhom
  exact Iso.ext hhom_eq

/-- Let `B S hS 𝒳 U` be as in the file variables, `c : StackInGroupoids.Hom
(schemeStack U.left.obj) 𝒳.X`, and `hc` hold for all `T` and `h : T ⟶ U.left.obj` as in the
statement. For `W W' : (BigFppfOver B U.left.obj U.left.property)ᵒᵖ` and `f : W' ⟶ W` in
that opposite category, there exist a total-category morphism `χ` from the evaluated object
at `W` to the evaluated object at `W'` (the fibre objects in the statement, built from the
triples at `W` and `W'` using `hc`), together with `vlh : W.unop.left.obj ⟶ W'.unop.left.obj`,
`χToBig`, `hbase`, `hvlh` and `hproof` as in the statement, such that `χ` is cartesian over
`χToBig.base` — i.e. over the scheme map underlying `f.unop`, namely `vlh` by `hbase` and
`hvlh`, in the direction from the evaluated object at `W` to that at `W'` — the image of `χ`
under `toCatFiberedInGroupoidsToObj B S hS 𝒳` is `χToBig` conjugated by the `eqToHom`
identifications, and the fibre component of `χToBig` is given by the pseudonaturality
`c.naturality (vlh.op.toLoc)` together with `hproof` identifying the represented sections. -/
theorem exists_chi (c : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X)
    (hc : ∀ (T : Scheme.{u}) (h : T ⟶ U.left.obj),
      𝒳.str ((c.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ U.hom.hom)
    (W W' : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ) (f : W' ⟶ W) :
    ∃ (χ : (⟨toCatFiberedInGroupoidsObj B S hS
          (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
            (c.app (.mk (op W.unop.left.obj))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
            hc W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳),
          toCatFiberedInGroupoids_p_obj B S hS _⟩ :
          (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
            ((Over.iteratedSliceBackward U).obj W.unop).left).val ⟶
        (⟨toCatFiberedInGroupoidsObj B S hS
          (⟨⟨((Over.iteratedSliceBackward U).obj W'.unop).left,
            (c.app (.mk (op W'.unop.left.obj))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W'.unop.left.obj ⟶ U.left.obj))
                from ⟨⟨W'.unop.hom.hom⟩⟩)⟩,
            hc W'.unop.left.obj W'.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳),
          toCatFiberedInGroupoids_p_obj B S hS _⟩ :
          (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
            ((Over.iteratedSliceBackward U).obj W'.unop).left).val)
      (vlh : W.unop.left.obj ⟶ W'.unop.left.obj)
      (χToBig : ToBigFppfHom
        (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
          (c.app (.mk (op W.unop.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
              from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
          hc W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)
        (⟨⟨((Over.iteratedSliceBackward U).obj W'.unop).left,
          (c.app (.mk (op W'.unop.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W'.unop.left.obj ⟶ U.left.obj))
              from ⟨⟨W'.unop.hom.hom⟩⟩)⟩,
          hc W'.unop.left.obj W'.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳))
      (hbase : χToBig.base =
        (CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop).left)
      (hvlh : χToBig.base.left.hom = vlh)
      (hproof : ((schemeStack U.left.obj).toSchPseudofunctor.map
            (vlh.op.toLoc)).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W'.unop.left.obj ⟶ U.left.obj))
              from ⟨⟨W'.unop.hom.hom⟩⟩) =
          (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
            from ⟨⟨W.unop.hom.hom⟩⟩)),
      (toCatFiberedInGroupoidsToObj B S hS 𝒳).map χ =
        eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _) ≫ χToBig ≫
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _).symm ∧
      χToBig.fiber ≫ eqToHom (congrArg (fun q =>
          (𝒳.X.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            ((⟨⟨((Over.iteratedSliceBackward U).obj W'.unop).left,
              (c.app (.mk (op W'.unop.left.obj))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W'.unop.left.obj ⟶ U.left.obj))
                  from ⟨⟨W'.unop.hom.hom⟩⟩)⟩,
              hc W'.unop.left.obj W'.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳).fiber)) hvlh) =
        (c.app (.mk (op W.unop.left.obj))).toFunctor.map (eqToHom hproof.symm) ≫
          (Cat.Hom.toNatIso
            (c.naturality (vlh.op.toLoc))).hom.app
            (show ULift.{u + 1} (Discrete (W'.unop.left.obj ⟶ U.left.obj))
              from ⟨⟨W'.unop.hom.hom⟩⟩) ∧
      (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift χToBig.base χ :=
  by
  set G := (Over.iteratedSliceBackward U).obj W.unop with hG
  set G' := (Over.iteratedSliceBackward U).obj W'.unop with hG'
  set vlh : W.unop.left.obj ⟶ W'.unop.left.obj :=
    ((CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop).left).left.hom with hvlhdef
  have hvlhu : vlh ≫ W'.unop.hom.hom = W.unop.hom.hom :=
    congrArg (fun k => k.left.hom)
      (Over.w (CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop))
  have hproof : ((schemeStack U.left.obj).toSchPseudofunctor.map vlh.op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (W'.unop.left.obj ⟶ U.left.obj))
          from ⟨⟨W'.unop.hom.hom⟩⟩) =
      (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
        from ⟨⟨W.unop.hom.hom⟩⟩) := by
    show ((Pseudofunctor.ofPresheaf (yoneda.obj U.left.obj)).map vlh.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W'.unop.left.obj ⟶ U.left.obj))
            from ⟨⟨W'.unop.hom.hom⟩⟩) =
        (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
          from ⟨⟨W.unop.hom.hom⟩⟩)
    simp [hvlhu]
  set χToBig : ToBigFppfHom
      (⟨⟨G.left, (c.app (.mk (op W.unop.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
            from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
        hc W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)
      (⟨⟨G'.left, (c.app (.mk (op W'.unop.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W'.unop.left.obj ⟶ U.left.obj))
            from ⟨⟨W'.unop.hom.hom⟩⟩)⟩,
        hc W'.unop.left.obj W'.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳) :=
    ⟨(CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop).left,
      (c.app (.mk (op W.unop.left.obj))).toFunctor.map (eqToHom hproof.symm) ≫
        (Cat.Hom.toNatIso (c.naturality vlh.op.toLoc)).hom.app
          (show ULift.{u + 1} (Discrete (W'.unop.left.obj ⟶ U.left.obj))
            from ⟨⟨W'.unop.hom.hom⟩⟩)⟩ with hχdef
  have hχlift : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
      ((CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop).left)
      ((toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
        (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _) ≫ χToBig ≫
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _).symm)) := by
    apply CategoryTheory.IsHomLift.of_fac' _ _ _
      (toCatFiberedInGroupoids_p_obj B S hS
        (⟨⟨G.left, (c.app (.mk (op W.unop.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
              from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
          hc W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳))
      (toCatFiberedInGroupoids_p_obj B S hS
        (⟨⟨G'.left, (c.app (.mk (op W'.unop.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W'.unop.left.obj ⟶ U.left.obj))
              from ⟨⟨W'.unop.hom.hom⟩⟩)⟩,
          hc W'.unop.left.obj W'.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳))
    have hmapEqProj : ∀ {X Y : ToBigFppfObj B S hS 𝒳} (h : X = Y),
          (toBigFppfProj B S hS 𝒳).map (eqToHom h) =
            eqToHom (congrArg (toBigFppfProj B S hS 𝒳).obj h) := by
        intro X Y h
        cases h
        simp
    have h1 : ((toCatFiberedInGroupoidsToObj B S hS 𝒳) ⋙ toBigFppfProj B S hS 𝒳).map
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
            (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _) ≫ χToBig ≫
              eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _).symm)) =
        eqToHom (congrArg (toBigFppfProj B S hS 𝒳).obj
          (toCatFiberedInGroupoidsToObj_obj B S hS _)) ≫
        eqToHom (toBigFppfProj_obj B S hS 𝒳 _) ≫
        (CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop).left ≫
        eqToHom (toBigFppfProj_obj B S hS 𝒳 _).symm ≫
        eqToHom (congrArg (toBigFppfProj B S hS 𝒳).obj
          (toCatFiberedInGroupoidsToObj_obj B S hS _).symm) := by
      show (toBigFppfProj B S hS 𝒳).map
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).map
            ((toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
              (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _) ≫ χToBig ≫
                eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _).symm))) = _
      rw [(toCatFiberedInGroupoidsToObj B S hS 𝒳).map_preimage]
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      simp only [hχdef, hmapEqProj, toBigFppfProj_map, CategoryTheory.Category.assoc,
        CategoryTheory.eqToHom_trans]
    have hnat := (eqToHom (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳).symm).naturality
      ((toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
        (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _) ≫ χToBig ≫
          eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _).symm))
    simp only [eqToHom_app] at hnat
    have h2 : (toCatFiberedInGroupoids B S hS 𝒳).val.p.map
          ((toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
            (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _) ≫ χToBig ≫
              eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _).symm)) ≫
          eqToHom (Functor.congr_obj (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳).symm
            (toCatFiberedInGroupoidsObj B S hS
              (⟨⟨G'.left, (c.app (.mk (op W'.unop.left.obj))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (W'.unop.left.obj ⟶ U.left.obj))
                    from ⟨⟨W'.unop.hom.hom⟩⟩)⟩,
                hc W'.unop.left.obj W'.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳))) =
        eqToHom (toCatFiberedInGroupoids_p_obj B S hS
          (⟨⟨G.left, (c.app (.mk (op W.unop.left.obj))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
                from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
            hc W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)) ≫
        (CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop).left ≫
        eqToHom (toCatFiberedInGroupoids_p_obj B S hS
          (⟨⟨G'.left, (c.app (.mk (op W'.unop.left.obj))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (W'.unop.left.obj ⟶ U.left.obj))
                from ⟨⟨W'.unop.hom.hom⟩⟩)⟩,
            hc W'.unop.left.obj W'.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳)).symm ≫
        eqToHom (Functor.congr_obj (toCatFiberedInGroupoidsToObj_comp_proj B S hS 𝒳).symm
          (toCatFiberedInGroupoidsObj B S hS
            (⟨⟨G'.left, (c.app (.mk (op W'.unop.left.obj))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (W'.unop.left.obj ⟶ U.left.obj))
                  from ⟨⟨W'.unop.hom.hom⟩⟩)⟩,
              hc W'.unop.left.obj W'.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳))) := by
      rw [hnat, h1]
      simp [CategoryTheory.Category.assoc, CategoryTheory.eqToHom_trans,
        ← CategoryTheory.Functor.comp_obj, toCatFiberedInGroupoidsToObj_comp_proj,
        toCatFiberedInGroupoids_p_obj, toBigFppfProj_obj]
    exact (cancel_mono _).mp h2
  refine ⟨(toCatFiberedInGroupoidsToObj B S hS 𝒳).preimage
      (eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _) ≫ χToBig ≫
        eqToHom (toCatFiberedInGroupoidsToObj_obj B S hS _).symm), vlh, χToBig, rfl, rfl,
    hproof, (toCatFiberedInGroupoidsToObj B S hS 𝒳).map_preimage _, ?_, hχlift⟩
  simp only [hχdef, CategoryTheory.eqToHom_refl, CategoryTheory.Category.comp_id]
  rfl

/-- Coherence under restriction for the fibre isomorphisms `αW αW'` at `W W'`
(`f : W' ⟶ W`), characterized by `hfacW hfacW'`, the `IsHomLift` conditions on
`ψW ψW' αW αW' χ`, and `hcompat : χ ≫ ψW' ≫ e.inv = ψW ≫ e.inv` for the fixed vertical
isomorphism `e` over `𝟙 U`: `αW` and `αW'` intertwine the cartesian transport along `f`. -/
theorem morRestrict_coherence
    (x : (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber U)
    (c : StackInGroupoids.Hom (schemeStack U.left.obj) 𝒳.X)
    (hc_id : 𝒳.str ((c.app (.mk (op U.left.obj))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)) = U.hom.hom)
    (hc : ∀ (T : Scheme.{u}) (h : T ⟶ U.left.obj),
      𝒳.str ((c.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U.left.obj)) from ⟨⟨h⟩⟩)) = h ≫ U.hom.hom)
    (e : x.val ≅ (toCatFiberedInGroupoidsObj B S hS (⟨⟨U, (c.app (.mk (op U.left.obj))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, hc_id⟩ :
        ToBigFppfObj B S hS 𝒳)))
    (he : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 U) e.hom)
    [((toCatFiberedInGroupoids B S hS 𝒳).val.p).IsFibered]
    (W W' : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ) (f : W' ⟶ W)
    (αW : (Stacks.CategoryTheory.Functor.pullbackFiber (toCatFiberedInGroupoids B S hS 𝒳).val.p) x
        ((Over.iteratedSliceBackward U).obj W.unop).hom ≅
      (⟨toCatFiberedInGroupoidsObj B S hS
        (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
          (c.app (.mk (op W.unop.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
              from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
          hc W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳),
        toCatFiberedInGroupoids_p_obj B S hS _⟩ :
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
          ((Over.iteratedSliceBackward U).obj W.unop).left))
    (αW' : (Stacks.CategoryTheory.Functor.pullbackFiber (toCatFiberedInGroupoids B S hS 𝒳).val.p) x
        ((Over.iteratedSliceBackward U).obj W'.unop).hom ≅
      (⟨toCatFiberedInGroupoidsObj B S hS
        (⟨⟨((Over.iteratedSliceBackward U).obj W'.unop).left,
          (c.app (.mk (op W'.unop.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W'.unop.left.obj ⟶ U.left.obj))
              from ⟨⟨W'.unop.hom.hom⟩⟩)⟩,
          hc W'.unop.left.obj W'.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳),
        toCatFiberedInGroupoids_p_obj B S hS _⟩ :
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
          ((Over.iteratedSliceBackward U).obj W'.unop).left))
    (ψW : (⟨toCatFiberedInGroupoidsObj B S hS
        (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
          (c.app (.mk (op W.unop.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
              from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
          hc W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳),
        toCatFiberedInGroupoids_p_obj B S hS _⟩ :
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
          ((Over.iteratedSliceBackward U).obj W.unop).left).val ⟶
        toCatFiberedInGroupoidsObj B S hS
          (⟨⟨U, (c.app (.mk (op U.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, hc_id⟩ :
            ToBigFppfObj B S hS 𝒳))
    (ψW' : (⟨toCatFiberedInGroupoidsObj B S hS
        (⟨⟨((Over.iteratedSliceBackward U).obj W'.unop).left,
          (c.app (.mk (op W'.unop.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W'.unop.left.obj ⟶ U.left.obj))
              from ⟨⟨W'.unop.hom.hom⟩⟩)⟩,
          hc W'.unop.left.obj W'.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳),
        toCatFiberedInGroupoids_p_obj B S hS _⟩ :
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
          ((Over.iteratedSliceBackward U).obj W'.unop).left).val ⟶
        toCatFiberedInGroupoidsObj B S hS
          (⟨⟨U, (c.app (.mk (op U.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, hc_id⟩ :
            ToBigFppfObj B S hS 𝒳))
    (χ : (⟨toCatFiberedInGroupoidsObj B S hS
        (⟨⟨((Over.iteratedSliceBackward U).obj W.unop).left,
          (c.app (.mk (op W.unop.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W.unop.left.obj ⟶ U.left.obj))
              from ⟨⟨W.unop.hom.hom⟩⟩)⟩,
          hc W.unop.left.obj W.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳),
        toCatFiberedInGroupoids_p_obj B S hS _⟩ :
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
          ((Over.iteratedSliceBackward U).obj W.unop).left).val ⟶
        (⟨toCatFiberedInGroupoidsObj B S hS
        (⟨⟨((Over.iteratedSliceBackward U).obj W'.unop).left,
          (c.app (.mk (op W'.unop.left.obj))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (W'.unop.left.obj ⟶ U.left.obj))
              from ⟨⟨W'.unop.hom.hom⟩⟩)⟩,
          hc W'.unop.left.obj W'.unop.hom.hom⟩ : ToBigFppfObj B S hS 𝒳),
        toCatFiberedInGroupoids_p_obj B S hS _⟩ :
        (toCatFiberedInGroupoids B S hS 𝒳).val.p.Fiber
          ((Over.iteratedSliceBackward U).obj W'.unop).left).val)
    (hfacW : CategoryTheory.Functor.Fiber.fiberInclusion.map αW.hom ≫ (ψW ≫ e.inv) =
      CategoryTheory.Functor.IsPreFibered.pullbackMap x.property
        ((Over.iteratedSliceBackward U).obj W.unop).hom)
    (hfacW' : CategoryTheory.Functor.Fiber.fiberInclusion.map αW'.hom ≫ (ψW' ≫ e.inv) =
      CategoryTheory.Functor.IsPreFibered.pullbackMap x.property
        ((Over.iteratedSliceBackward U).obj W'.unop).hom)
    (hψW : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
      ((Over.iteratedSliceBackward U).obj W.unop).hom ψW)
    (hψW' : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
      ((Over.iteratedSliceBackward U).obj W'.unop).hom ψW')
    (hαW : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
      (𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left)
      (CategoryTheory.Functor.Fiber.fiberInclusion.map αW.hom))
    (hαW' : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
      (𝟙 ((Over.iteratedSliceBackward U).obj W'.unop).left)
      (CategoryTheory.Functor.Fiber.fiberInclusion.map αW'.hom))
    (hχlift : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
      ((CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop).left) χ)
    (hcompat : χ ≫ ψW' ≫ e.inv = ψW ≫ e.inv) :
    CategoryTheory.Functor.Fiber.fiberInclusion.map αW.hom ≫ χ =
      Stacks.CategoryTheory.Functor.pullbackFiberMap (toCatFiberedInGroupoids B S hS 𝒳).val.p x
        (CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop) ≫
        CategoryTheory.Functor.Fiber.fiberInclusion.map αW'.hom :=
  by
  have hp : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (toCatFiberedInGroupoids B S hS 𝒳).val.p) :=
    (toCatFiberedInGroupoids B S hS 𝒳).isFiberedInGroupoids
  haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 U) e.hom := he
  haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift (𝟙 U) e.inv := by
    apply CategoryTheory.IsHomLift.of_fac' _ _ _
      (toCatFiberedInGroupoids_p_obj B S hS
        (⟨⟨U, (c.app (.mk (op U.left.obj))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, hc_id⟩ :
          ToBigFppfObj B S hS 𝒳)) x.property
    have hfac := CategoryTheory.IsHomLift.fac' ((toCatFiberedInGroupoids B S hS 𝒳).val.p)
      (𝟙 U) e.hom
    calc (toCatFiberedInGroupoids B S hS 𝒳).val.p.map e.inv
        = CategoryTheory.inv ((toCatFiberedInGroupoids B S hS 𝒳).val.p.map e.hom) := by
          rw [← CategoryTheory.Functor.map_inv,
            CategoryTheory.IsIso.eq_inv_of_hom_inv_id (Iso.hom_inv_id e)]
      _ = eqToHom (toCatFiberedInGroupoids_p_obj B S hS
            (⟨⟨U, (c.app (.mk (op U.left.obj))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩, hc_id⟩ :
              ToBigFppfObj B S hS 𝒳)) ≫ 𝟙 U ≫ eqToHom x.property.symm := by
          have h1 : (toCatFiberedInGroupoids B S hS 𝒳).val.p.map e.hom =
              eqToHom x.property ≫ 𝟙 U ≫
                eqToHom (toCatFiberedInGroupoids_p_obj B S hS
                  (⟨⟨U, (c.app (.mk (op U.left.obj))).toFunctor.obj
                    (show ULift.{u + 1} (Discrete (U.left.obj ⟶ U.left.obj)) from ⟨⟨𝟙 _⟩⟩)⟩,
                    hc_id⟩ : ToBigFppfObj B S hS 𝒳)).symm := by
            rw [hfac]
          simp only [h1, CategoryTheory.IsIso.inv_comp, CategoryTheory.inv_eqToHom,
            CategoryTheory.IsIso.inv_id]
          rw [CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id,
            CategoryTheory.eqToHom_trans]
  haveI := hψW'
  haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
      ((Over.iteratedSliceBackward U).obj W'.unop).hom (ψW' ≫ e.inv) := by
    simpa using (inferInstance :
      (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
        (((Over.iteratedSliceBackward U).obj W'.unop).hom ≫ 𝟙 U) (ψW' ≫ e.inv))
  haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsStronglyCartesian
      ((Over.iteratedSliceBackward U).obj W'.unop).hom (ψW' ≫ e.inv) :=
    hp.isStronglyCartesian_homLift _ _
  haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
      ((Over.iteratedSliceBackward U).obj W'.unop).hom
      (CategoryTheory.Functor.IsPreFibered.pullbackMap x.property
        ((Over.iteratedSliceBackward U).obj W'.unop).hom) :=
    inferInstanceAs ((toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift _
      (CategoryTheory.Functor.IsPreFibered.pullbackMap x.property _))
  have hf' : ((Over.iteratedSliceBackward U).obj W.unop).hom =
      ((CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop).left) ≫
        ((Over.iteratedSliceBackward U).obj W'.unop).hom :=
    (Over.w (CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop)).symm
  have hLHS : (CategoryTheory.Functor.Fiber.fiberInclusion.map αW.hom ≫ χ) ≫
        (ψW' ≫ e.inv) =
      CategoryTheory.Functor.IsPreFibered.pullbackMap x.property
        ((Over.iteratedSliceBackward U).obj W.unop).hom := by
    calc (CategoryTheory.Functor.Fiber.fiberInclusion.map αW.hom ≫ χ) ≫ (ψW' ≫ e.inv)
        = CategoryTheory.Functor.Fiber.fiberInclusion.map αW.hom ≫ (χ ≫ ψW' ≫ e.inv) := by
          rw [CategoryTheory.Category.assoc]
      _ = CategoryTheory.Functor.Fiber.fiberInclusion.map αW.hom ≫ (ψW ≫ e.inv) := by
          rw [hcompat]
      _ = CategoryTheory.Functor.IsPreFibered.pullbackMap x.property
            ((Over.iteratedSliceBackward U).obj W.unop).hom := hfacW
  have hRHS : (Stacks.CategoryTheory.Functor.pullbackFiberMap (toCatFiberedInGroupoids B S hS 𝒳).val.p x
        (CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop) ≫
        CategoryTheory.Functor.Fiber.fiberInclusion.map αW'.hom) ≫ (ψW' ≫ e.inv) =
      CategoryTheory.Functor.IsPreFibered.pullbackMap x.property
        ((Over.iteratedSliceBackward U).obj W.unop).hom := by
    calc (Stacks.CategoryTheory.Functor.pullbackFiberMap (toCatFiberedInGroupoids B S hS 𝒳).val.p x
          (CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop) ≫
          CategoryTheory.Functor.Fiber.fiberInclusion.map αW'.hom) ≫ (ψW' ≫ e.inv)
        = Stacks.CategoryTheory.Functor.pullbackFiberMap (toCatFiberedInGroupoids B S hS 𝒳).val.p x
            (CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop) ≫
            CategoryTheory.Functor.IsPreFibered.pullbackMap x.property
              ((Over.iteratedSliceBackward U).obj W'.unop).hom := by
          rw [CategoryTheory.Category.assoc, hfacW']
      _ = CategoryTheory.Functor.IsPreFibered.pullbackMap x.property
            ((Over.iteratedSliceBackward U).obj W.unop).hom := by
          show (CategoryTheory.Functor.IsStronglyCartesian.map
              (toCatFiberedInGroupoids B S hS 𝒳).val.p
              ((Over.iteratedSliceBackward U).obj W'.unop).hom
              (CategoryTheory.Functor.IsPreFibered.pullbackMap x.property
                ((Over.iteratedSliceBackward U).obj W'.unop).hom) hf'
              (CategoryTheory.Functor.IsPreFibered.pullbackMap x.property
                ((Over.iteratedSliceBackward U).obj W.unop).hom)) ≫
              CategoryTheory.Functor.IsPreFibered.pullbackMap x.property
                ((Over.iteratedSliceBackward U).obj W'.unop).hom =
            CategoryTheory.Functor.IsPreFibered.pullbackMap x.property
              ((Over.iteratedSliceBackward U).obj W.unop).hom
          exact CategoryTheory.Functor.IsStronglyCartesian.fac
            (toCatFiberedInGroupoids B S hS 𝒳).val.p
            ((Over.iteratedSliceBackward U).obj W'.unop).hom
            (CategoryTheory.Functor.IsPreFibered.pullbackMap x.property
              ((Over.iteratedSliceBackward U).obj W'.unop).hom) hf'
            (CategoryTheory.Functor.IsPreFibered.pullbackMap x.property
              ((Over.iteratedSliceBackward U).obj W.unop).hom)
  haveI := hαW
  haveI := hχlift
  have hcomp₁ : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
      (𝟙 ((Over.iteratedSliceBackward U).obj W.unop).left ≫
        ((CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop).left))
      (CategoryTheory.Functor.Fiber.fiberInclusion.map αW.hom ≫ χ) := inferInstance
  haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
      ((CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop).left)
      (CategoryTheory.Functor.Fiber.fiberInclusion.map αW.hom ≫ χ) := by
    simpa using hcomp₁
  haveI := hαW'
  have hcomp₂ : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
      (((CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop).left) ≫
        𝟙 ((Over.iteratedSliceBackward U).obj W'.unop).left)
      (Stacks.CategoryTheory.Functor.pullbackFiberMap (toCatFiberedInGroupoids B S hS 𝒳).val.p x
        (CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop) ≫
        CategoryTheory.Functor.Fiber.fiberInclusion.map αW'.hom) := inferInstance
  haveI : (toCatFiberedInGroupoids B S hS 𝒳).val.p.IsHomLift
      ((CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop).left)
      (Stacks.CategoryTheory.Functor.pullbackFiberMap (toCatFiberedInGroupoids B S hS 𝒳).val.p x
        (CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop) ≫
        CategoryTheory.Functor.Fiber.fiberInclusion.map αW'.hom) := by
    simpa using hcomp₂
  exact (CategoryTheory.Functor.IsStronglyCartesian.map_uniq
      (toCatFiberedInGroupoids B S hS 𝒳).val.p _
      (ψW' ≫ e.inv) hf'
      (CategoryTheory.Functor.IsPreFibered.pullbackMap x.property
        ((Over.iteratedSliceBackward U).obj W.unop).hom)
      (CategoryTheory.Functor.Fiber.fiberInclusion.map αW.hom ≫ χ) hLHS).trans
    (CategoryTheory.Functor.IsStronglyCartesian.map_uniq
      (toCatFiberedInGroupoids B S hS 𝒳).val.p _
      (ψW' ≫ e.inv) hf'
      (CategoryTheory.Functor.IsPreFibered.pullbackMap x.property
        ((Over.iteratedSliceBackward U).obj W.unop).hom)
      (Stacks.CategoryTheory.Functor.pullbackFiberMap (toCatFiberedInGroupoids B S hS 𝒳).val.p x
        (CategoryTheory.Functor.map (Over.iteratedSliceBackward U) f.unop) ≫
        CategoryTheory.Functor.Fiber.fiberInclusion.map αW'.hom) hRHS).symm

end HodgeAtoms.Stack.StacksBridge
