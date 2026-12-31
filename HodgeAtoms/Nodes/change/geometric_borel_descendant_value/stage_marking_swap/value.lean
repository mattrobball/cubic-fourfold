module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.trivial_action_eval_iso
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))


local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

variable {L : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) L)

theorem mixedSwap_eval_transport
    (hL : ∀ i, IsGroupoid (L.obj ⟨i⟩))
    {Q R : Mod (Over S) (T).X} (m : Q ⟶ R)
    {U V : Over S} (b : U = V) (s : U ⟶ Q.X)
    (f : CoherentEquivariantMaps T A Q) (g : CoherentEquivariantMaps T A R)
    (φ : f ⟶ (coherentEquivariantMapsPrecomp T A m).obj g) :
    ∃ e : (⟨V, coherentEquivariantMap_at T A R V (eqToHom b.symm ≫ s ≫ m.hom) g⟩ :
        L.CoGrothendieck) ≅ ⟨U, coherentEquivariantMap_at T A Q U s f⟩,
      e.hom.base = eqToHom b.symm := by
  subst V
  rw [eqToHom_refl, Category.id_comp]
  have := hL (op U)
  let a : coherentEquivariantMap_at T A Q U s f ⟶
      coherentEquivariantMap_at T A R U (s ≫ m.hom) g :=
    coherentEquivariantMap_at_map T A Q U s φ
  exact ⟨(Pseudofunctor.CoGrothendieck.ι L U).mapIso (asIso a).symm, rfl⟩

theorem mixedSwap_eval_cancel (α : A.action ⟶ A.action) (K : L ⟶ L)
    (hK : (show L ⟶ L from Eq.mp
      (congrArg (fun C : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1} => C ⟶ C) A.restrict)
      ((yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).vcomp K =
        Pseudofunctor.StrongTrans.id L)
    (y : StackActionQuotientTotal T A) (U : Over S)
    (s : U ⟶ ((torsorTotalSpace T).obj y.base).X) :
    (K.app ⟨op U⟩).toFunctor.obj (coherentEquivariantMap_at T A _ U s
      ((stackActionQuotientTotalMap T α).obj y).fiber) =
        coherentEquivariantMap_at T A _ U s y.fiber := by
  obtain ⟨act, h⟩ := A
  subst L
  refine (congrArg (K.app ⟨op U⟩).toFunctor.obj
    (coherentEquivariantMap_at_totalMap T α y U s)).trans ?_
  exact congrArg (fun t => (t.app ⟨op U⟩).toFunctor.obj
    (coherentEquivariantMap_at T ⟨act, rfl⟩ _ U s y.fiber)) hK

theorem mixedSwap_value (hL : ∀ i, IsGroupoid (L.obj ⟨i⟩))
    (α : A.action ⟶ A.action) (K : L ⟶ L)
    (hK : (show L ⟶ L from Eq.mp
      (congrArg (fun C : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1} => C ⟶ C) A.restrict)
      ((yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).vcomp K =
        Pseudofunctor.StrongTrans.id L)
    (w y : StackActionQuotientTotal T A) (a : w ⟶ (stackActionQuotientTotalMap T α).obj y)
    (b : w.base.base = y.base.base) (s : w.base.base ⟶ ((torsorTotalSpace T).obj w.base).X)
    (x : L.CoGrothendieck)
    (e : (⟨w.base.base, coherentEquivariantMap_at T A _ _ s w.fiber⟩ : L.CoGrothendieck) ≅ x) :
    ∃ i : (⟨y.base.base, coherentEquivariantMap_at T A ((torsorTotalSpace T).obj y.base) y.base.base
        (eqToHom b.symm ≫ s ≫ ((torsorTotalSpace T).map a.base).hom) y.fiber⟩ :
          L.CoGrothendieck) ≅ (map K).obj x,
      i.hom.base = eqToHom b.symm ≫ e.hom.base := by
  obtain ⟨i, hi⟩ := mixedSwap_eval_transport A hL ((torsorTotalSpace T).map a.base)
    b s w.fiber ((stackActionQuotientTotalMap T α).obj y).fiber a.fiber
  erw [← mixedSwap_eval_cancel A α K hK y y.base.base
    (eqToHom b.symm ≫ s ≫ ((torsorTotalSpace T).map a.base).hom)]
  refine ⟨(map K).mapIso (i ≪≫ e), ?_⟩
  exact congrArg (fun f => f ≫ e.hom.base) hi

end HodgeAtoms
