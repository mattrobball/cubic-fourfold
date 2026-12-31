module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.coherentEquivariantMapsPrecomp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.trivial_action_eval_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.StackActionQuotientTotal

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u
namespace HodgeAtoms.Stack

set_option cleanup.letToHave false

/-- A vertical evaluation witness over a labelled point identifies its value with
the value after transporting the section along a map of torsors. -/
theorem markedChart_eval_witness {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (U : Over S) (hU : IsGroupoid (F.obj ⟨op U⟩))
    (v : F.obj ⟨op U⟩) (z : A.action.Grothendieck)
    (e : z.base = (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U))
    (hv : HEq v z.fiber)
    (y w : StackActionQuotientTotal G A)
    (s : z.base.base.unop ⟶ ((torsorTotalSpace G).obj y.base).X)
    (b : y ⟶ w) (i : y.fiber.val.obj ⟨z.base, ⟨⟨s⟩⟩⟩ ≅ z)
    (hi : (Pseudofunctor.Grothendieck.forget A.action).IsHomLift (𝟙 z.base) i.hom) :
    Nonempty (v ≅ coherentEquivariantMap_at G A ((torsorTotalSpace G).obj w.base) U
      (eqToHom (congrArg (fun j => j.base.unop) e.symm) ≫ s ≫
        ((torsorTotalSpace G).map b.base).hom) w.fiber) := by
  obtain ⟨act, hr⟩ := A
  subst hr
  let q := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
  have hz : z = (⟨q, v⟩ : act.Grothendieck) := Pseudofunctor.Grothendieck.ext e hv.symm
  subst z
  let A' : CoherentGroupPresheafAction (yonedaGrp.obj G)
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp act) := ⟨act, rfl⟩
  let l : SchemeActionLabels G ((torsorTotalSpace G).obj y.base) := ⟨q, ⟨⟨s⟩⟩⟩
  let a := coherentEquivariantMap_at G A' ((torsorTotalSpace G).obj y.base) U s y.fiber
  have castObj {C D : Cat.{u,u+1}} (h : C = D) (x : C) :
      HEq ((eqToHom h).toFunctor.obj x) x := by subst h; rfl
  have hx : y.fiber.val.obj l = (⟨q, a⟩ : act.Grothendieck) :=
    Pseudofunctor.Grothendieck.ext (Functor.congr_obj y.fiber.property l) (castObj _ _).symm
  have h : ∃ j : (⟨q, a⟩ : act.Grothendieck) ≅ ⟨q, v⟩,
      (Pseudofunctor.Grothendieck.forget act).IsHomLift (𝟙 q) j.hom := by
    rw [← hx]
    exact ⟨i, hi⟩
  obtain ⟨j, hj⟩ := h
  have he : 𝟙 q = j.hom.base :=
    @CategoryTheory.IsHomLift.eq_of_isHomLift _ _ _ _ (Pseudofunctor.Grothendieck.forget act)
      ⟨q, a⟩ ⟨q, v⟩ (𝟙 q) j.hom hj
  let av : a ⟶ v := (act.mapId ⟨q⟩).inv.toNatTrans.app a ≫
    eqToHom (congrArg (fun f : q ⟶ q => (act.map f.toLoc).toFunctor.obj a) he) ≫ j.hom.fiber
  let aw : a ⟶ coherentEquivariantMap_at G A' ((torsorTotalSpace G).obj w.base) U
      (s ≫ ((torsorTotalSpace G).map b.base).hom) w.fiber :=
    coherentEquivariantMap_at_map G A' ((torsorTotalSpace G).obj y.base) U s b.fiber
  have : IsIso av := IsGroupoid.all_isIso av
  have : IsIso aw := IsGroupoid.all_isIso aw
  simp only [eqToHom_refl, Category.id_comp]
  exact ⟨(asIso av).symm ≪≫ asIso aw⟩

end HodgeAtoms.Stack
