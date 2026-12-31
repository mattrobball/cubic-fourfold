module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.action_total_point_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorTotalSpace
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_vertical_fill
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point

/-! # Arrows of the total category of the trivial action quotient

For the trivial action, the values of an equivariant map on labelled points may be read in the
total category of the stack, forgetting the group labels. An arrow of torsors with equivariant
maps then has a component at every labelled point, and an arrow out of a trivial torsor is the
same as a map of torsors together with its component at the unit section. -/

public section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))
  (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})

variable {G F}

set_option quotPrecheck false in
local notation "TotalMaps" =>
  (Pseudofunctor.CoGrothendieck (strictPseudofunctor (trivialMapsDiagram G F (torsorTotalSpace G))))

variable [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- The unit section of the trivial torsor over `U` is initial among its labelled points. -/
private noncomputable def unitSectionInitial (U : Over S) :
    Limits.IsInitial (unitLabel (G := G)
      (Q := (torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U))
      ((trivialTorsorPointedFamily G).sec U)) :=
  let x := (trivialTorsorFunctor G).obj U
  letI : @IsFppfGTorsor S G.X x.base ((torsorTotalSpace G).obj x).X _
      ((torsorTotalSpace G).obj x).mod x.fiber.π := x.fiber.isTorsor
  torsorSectionIsInitialLabelledPoint G ((torsorTotalSpace G).obj x) x.fiber.π
    ((trivialTorsorPointedFamily G).sec U) ((trivialTorsorPointedFamily G).sec_π U)

/-- Two arrows out of a trivial torsor agree when their maps of torsors agree and their components
at the unit section agree. -/
@[blueprint "trivial_torsor_equivariant_hom"]
theorem trivialTorsorArrow_ext (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) {U : Over S}
    {ψ : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F)
      ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U))}
    {w' : TotalMaps} (α α' : (⟨(trivialTorsorFunctor G).obj U, ψ⟩ : TotalMaps) ⟶ w')
    (hb : α.base = α'.base)
    (heq : HEq (trivialPointMap G F (torsorTotalSpace G) α
        (unitLabel ((trivialTorsorPointedFamily G).sec U)))
      (trivialPointMap G F (torsorTotalSpace G) α'
        (unitLabel ((trivialTorsorPointedFamily G).sec U)))) : α = α' := by
  have hG : ∀ z, IsGroupoid ((trivialCoherentAction (yonedaGrp.obj G) F).action.obj z) :=
    fun z => action_fiber_isGroupoid (trivialCoherentAction (yonedaGrp.obj G) F) hF z.as
  rcases α with ⟨g, ξ⟩
  rcases α' with ⟨g', ξ'⟩
  dsimp only at hb
  subst hb
  let y : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F)
      ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U)) :=
    (coherentEquivariantMapsPrecomp G (trivialCoherentAction (yonedaGrp.obj G) F)
      ((torsorTotalSpace G).map g)).obj w'.fiber
  let η₁ : ψ ⟶ y := ξ
  let η₂ : ψ ⟶ y := ξ'
  have heq' : (grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F).map
        ((Functor.Fiber.fiberInclusion.map η₁).app
          (unitLabel ((trivialTorsorPointedFamily G).sec U))) =
      (grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F).map
        ((Functor.Fiber.fiberInclusion.map η₂).app
          (unitLabel ((trivialTorsorPointedFamily G).sec U))) := eq_of_heq heq
  have hbase : ∀ m, ((Functor.Fiber.fiberInclusion.obj ψ).obj m).base =
      ((Functor.Fiber.fiberInclusion.obj y).obj m).base := fun m =>
    (Functor.congr_obj ψ.property m).trans (Functor.congr_obj y.property m).symm
  have aux : ∀ {X Y : (trivialCoherentAction (yonedaGrp.obj G) F).action.Grothendieck}
      (f f' : X ⟶ Y), f.base = f'.base →
      (grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F).map f =
        (grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F).map f' →
      f = f' := by
    rintro X Y ⟨fb, ff⟩ ⟨gb, gf⟩ e k
    dsimp only at e
    subst e
    have : ff = gf := by
      injection k
    rw [this]
  have h₀ := aux _ _ ((PointedTorsorFamily.hom_app_base _ η₁ _ (hbase _)).trans
    (PointedTorsorFamily.hom_app_base _ η₂ _ (hbase _)).symm) heq'
  have h₁ : η₁ = η₂ := by
    apply Functor.Fiber.hom_ext
    apply NatTrans.ext
    funext m
    let a := (unitSectionInitial (G := G) U).to m
    have e := hbase m
    have n := (Functor.Fiber.fiberInclusion.map η₁).naturality a
    have n' := (Functor.Fiber.fiberInclusion.map η₂).naturality a
    rw [h₀] at n
    have hm := PointedTorsorFamily.hom_app_base _ η₁ m e
    have hm' := PointedTorsorFamily.hom_app_base _ η₂ m e
    obtain ⟨v, -, hv⟩ := groth_existsUnique_vertical
      ((Functor.Fiber.fiberInclusion.obj ψ).map a)
      ((Functor.Fiber.fiberInclusion.obj ψ).map a ≫
        (Functor.Fiber.fiberInclusion.map η₁).app m) e
      (by rw [Pseudofunctor.Grothendieck.categoryStruct_comp_base, hm])
    exact (hv _ ⟨hm, rfl⟩).trans (hv _ ⟨hm', n'.trans n.symm⟩).symm
  have h₂ : ξ = ξ' := h₁
  rw [h₂]

/-- An arrow out of a trivial torsor with a prescribed map of torsors and a prescribed component
at the unit section. -/
theorem trivialTorsorArrow_exists (hF : ∀ V : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨V⟩)) {U : Over S}
    (ψ : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F)
      ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U)))
    (w : TotalMaps) (g : (trivialTorsorFunctor G).obj U ⟶ w.base)
    (c : (trivialPointValues G F (torsorTotalSpace G) (d := (trivialTorsorFunctor G).obj U) ψ).obj
          (unitLabel ((trivialTorsorPointedFamily G).sec U)) ⟶
      (trivialPointValues G F (torsorTotalSpace G) w.fiber).obj
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map g)).obj
          (unitLabel ((trivialTorsorPointedFamily G).sec U))))
    (h : ((trivialPointValues G F (torsorTotalSpace G) (d := (trivialTorsorFunctor G).obj U) ψ).obj
          (unitLabel ((trivialTorsorPointedFamily G).sec U))).base =
      ((trivialPointValues G F (torsorTotalSpace G) w.fiber).obj
        ((schemeActionLabelsMap G ((torsorTotalSpace G).map g)).obj
          (unitLabel ((trivialTorsorPointedFamily G).sec U)))).base)
    (hc : c.base = eqToHom h) :
    ∃ α : (⟨(trivialTorsorFunctor G).obj U, ψ⟩ : TotalMaps) ⟶ w, α.base = g ∧
      HEq (trivialPointMap G F (torsorTotalSpace G) α
        (unitLabel ((trivialTorsorPointedFamily G).sec U))) c := by
  have hG : ∀ z, IsGroupoid ((trivialCoherentAction (yonedaGrp.obj G) F).action.obj z) :=
    fun z => action_fiber_isGroupoid (trivialCoherentAction (yonedaGrp.obj G) F) hF z.as
  let y : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F)
      ((torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U)) :=
    (coherentEquivariantMapsPrecomp G (trivialCoherentAction (yonedaGrp.obj G) F)
      ((torsorTotalSpace G).map g)).obj w.fiber
  let o := unitLabel (G := G)
    (Q := (torsorTotalSpace G).obj ((trivialTorsorFunctor G).obj U))
    ((trivialTorsorPointedFamily G).sec U)
  have hxy := ψ.property.trans y.property.symm
  have e : (ψ.val.obj o).base = (y.val.obj o).base := Functor.congr_obj hxy o
  have lift : ∀ (X Y : (trivialCoherentAction (yonedaGrp.obj G) F).action.Grothendieck)
      (h : X.base = Y.base)
      (k : (grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F).obj X ⟶
        (grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F).obj Y),
      k.base = eqToHom (congrArg Grothendieck.base h) →
      ∃ δ : X ⟶ Y, δ.base = eqToHom h ∧
        (grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F).map δ
          = k := by
    rintro ⟨a, x⟩ ⟨b, z⟩ h ⟨kb, kf⟩ hk
    dsimp only at h
    subst h
    change kb = 𝟙 a.base at hk
    subst hk
    exact ⟨⟨𝟙 a, kf⟩, rfl, rfl⟩
  have hc' : c.base = eqToHom (congrArg Grothendieck.base e) := hc
  obtain ⟨δ, hδ, hδc⟩ := lift (ψ.val.obj o) (y.val.obj o) e c hc'
  obtain ⟨ξ, ⟨hξ, hξo⟩, -⟩ := groth_existsUnique_vertical_natTrans (unitSectionInitial (G := G) U)
    ψ.val y.val hxy δ hδ
  have hlift : ((Functor.whiskeringRight _ _ _).obj (Pseudofunctor.Grothendieck.forget
      (trivialCoherentAction (yonedaGrp.obj G) F).action)).IsHomLift
      (𝟙 (Grothendieck.forget (schemeActionPoints G ((torsorTotalSpace G).obj
        ((trivialTorsorFunctor G).obj U)).X ⋙ discreteCat.{u, u}))) ξ := by
    apply IsHomLift.of_fac' _ _ _ ψ.property y.property
    apply NatTrans.ext
    funext l
    refine (hξ l).trans ?_
    simp
  let ζ : ψ ⟶ y := ⟨ξ, hlift⟩
  refine ⟨⟨g, ζ⟩, rfl, heq_of_eq ?_⟩
  exact (congrArg (grothendieckPrecomp _ F).map hξo).trans hδc

end HodgeAtoms.Stack
