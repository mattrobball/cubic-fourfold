module
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family»
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family».api
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.comp_left_hom
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.id_left_hom
public section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack
universe u

/-- Isomorphic marked curve families are stable together. -/
theorem MarkedCurveFamily.isStable_of_iso {T : Scheme.{u}} {r : ℕ} {F G : MarkedCurveFamily T r}
    (φ : F ≅ G) (hF : F.IsStable) : G.IsStable := by
  rw [MarkedCurveFamily.isStable_def] at hF ⊢
  intro K _ _ s F' P e he
  obtain ⟨hb, hm⟩ := he
  let c := (MarkedCurveFamily.pullbackFunctor s r).mapIso φ.symm
  let ψ : (G.pullback s).space.left.obj ≅ (F.pullback s).space.left.obj :=
    { hom := c.hom.1.left.hom
      inv := c.inv.1.left.hom
      hom_inv_id := by
        have h := congrArg (fun φ => φ.1.left.hom) c.hom_inv_id
        rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h
        exact h
      inv_hom_id := by
        have h := congrArg (fun φ => φ.1.left.hom) c.inv_hom_id
        rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h
        exact h }
  have hψb : ψ.hom ≫ (F.pullback s).space.hom.hom = (G.pullback s).space.hom.hom :=
    congrArg InducedCategory.Hom.hom (Over.w c.hom.1)
  have hψm (i : Fin r) :
      ((G.pullback s).marking i).hom ≫ ψ.hom = ((F.pullback s).marking i).hom :=
    congrArg InducedCategory.Hom.hom (c.hom.2 i)
  refine hF K s P (e ≪≫ ψ) ⟨?_, fun i => ?_⟩
  · rw [Iso.trans_hom, Category.assoc]
    exact (congrArg (e.hom ≫ ·) hψb).trans hb
  · rw [Iso.trans_hom, ← Category.assoc, hm i]
    exact hψm i

/-- A marked curve family is stable when its space is isomorphic, compatibly with the markings, to
the space of a stable family. -/
theorem MarkedCurveFamily.isStable_of_space_iso {T : Scheme.{u}} {r : ℕ}
    {E C : MarkedCurveFamily T r} (e : E.space ≅ C.space)
    (hm : ∀ i, E.marking i ≫ e.hom.left = C.marking i) (hE : E.IsStable) : C.IsStable := by
  have hm' (i : Fin r) : C.marking i ≫ e.inv.left = E.marking i := by
    rw [← hm i, Category.assoc, ← Over.comp_left, e.hom_inv_id, Over.id_left, Category.comp_id]
  let φ : E ≅ C :=
    { hom := ⟨e.hom, hm⟩
      inv := ⟨e.inv, hm'⟩
      hom_inv_id := Subtype.ext e.hom_inv_id
      inv_hom_id := Subtype.ext e.inv_hom_id }
  exact isStable_of_iso φ hE

/-- A marked curve family is stable when its pullback along an identity is. -/
theorem MarkedCurveFamily.isStable_pullback_id {T : Scheme.{u}} {r : ℕ}
    {C : MarkedCurveFamily T r} (hC : C.IsStable) : (C.pullback (𝟙 T)).IsStable :=
  isStable_of_iso ((MarkedCurveFamily.pullbackIdIso T r).app C).symm hC

/-- A pointed scheme family whose total space is identified with the space of a marked curve family,
compatibly with the base and the markings, is isomorphic to it. -/
theorem MarkedCurveFamily.nonempty_ofPointed_iso {T : Scheme.{u}} {r : ℕ}
    (P : PointedPrestableFamily T r) {F : MarkedCurveFamily T r}
    (e : yoneda.obj P.total ≅ F.space.left.obj)
    (hb : e.hom ≫ F.space.hom.hom = yoneda.map P.toBase)
    (hm : ∀ i, yoneda.map (P.marking i) ≫ e.hom = (F.marking i).hom) :
    Nonempty (MarkedCurveFamily.ofPointed P ≅ F) :=
  ⟨{ hom := MarkedCurveFamily.homMk e.hom hb hm
     inv := MarkedCurveFamily.homMk e.inv ((Iso.inv_comp_eq e).2 hb.symm)
       (fun j => (Iso.comp_inv_eq e).2 (hm j).symm)
     hom_inv_id := MarkedCurveFamily.hom_ext e.hom_inv_id
     inv_hom_id := MarkedCurveFamily.hom_ext e.inv_hom_id }⟩

end HodgeAtoms.Stack
