module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.AlgebraicGeometry.Pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry_public.open_immersion_chart_geometry
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The represented pullback of two representable open immersions into presheaves
of sets on schemes along a representable open immersion of presheaves whose
composite with the first immersion has dense range on points: both projections
are open immersions with dense range, and the common chart is integral. -/
@[blueprint "localization_open_common_chart"]
theorem localizationOpenCommonChart {MZ MW : SchemePresheaf.{u}}
    [IrreducibleSpace (Points MZ)] [IrreducibleSpace (Points MW)]
    {VZ VW : Scheme.{u}} [IsIntegral VZ] [IsIntegral VW]
    (jZ : yoneda.obj VZ ⟶ MZ) (jW : yoneda.obj VW ⟶ MW)
    (hjZ : (@IsOpenImmersion).presheaf jZ) (hjW : (@IsOpenImmersion).presheaf jW)
    (cph : MZ ⟶ MW) (hcopen : (@IsOpenImmersion).presheaf cph)
    (hgdense : DenseRange (Points.map (jZ ≫ cph))) :
    ∃ (U : Scheme.{u}) (i : U ⟶ VZ) (j : U ⟶ VW),
      yoneda.map i ≫ jZ ≫ cph = yoneda.map j ≫ jW ∧
      IsOpenImmersion i ∧ DenseRange i ∧ IsOpenImmersion j ∧ DenseRange j ∧
      IsIntegral U := by
  classical
  have ht : (@IsOpenImmersion).presheaf (jZ ≫ cph) :=
    MorphismProperty.comp_mem _ _ _ hjZ hcopen
  have hdW : DenseRange (Points.map jW) := by
    obtain ⟨w⟩ : Nonempty VW := ⟨genericPoint VW⟩
    exact (presheafOpen_range_isOpen jW hjW).dense
      ⟨Points.map jW (schemePoint VW w), schemePoint VW w, rfl⟩
  let U : Scheme.{u} := hjW.rep.pullback (jZ ≫ cph)
  let i : U ⟶ VZ := hjW.rep.snd (jZ ≫ cph)
  let j : U ⟶ VW := hjW.rep.fst' (jZ ≫ cph)
  have hiopen : IsOpenImmersion i := hjW.property_snd _
  have hchart : yoneda.map i ≫ jZ ≫ cph = yoneda.map j ≫ jW := by
    have hw : yoneda.map (hjW.rep.fst' (jZ ≫ cph)) ≫ jW =
        yoneda.map (hjW.rep.snd (jZ ≫ cph)) ≫ (jZ ≫ cph) := by
      simpa [hjW.rep.map_fst' (jZ ≫ cph)] using hjW.rep.w (jZ ≫ cph)
    exact hw.symm
  have hjopen : IsOpenImmersion j := by
    show IsOpenImmersion (hjW.rep.fst' (jZ ≫ cph))
    rw [← hjW.rep.symmetry_snd (g := jZ ≫ cph) ht.rep]
    have := ht.property_snd jW
    infer_instance
  have hidense : DenseRange i := pullbackSnd_denseRange jW hjW (jZ ≫ cph) ht hdW
  have hjdense : DenseRange j := by
    show DenseRange (hjW.rep.fst' (jZ ≫ cph))
    have hdenseOther : DenseRange (ht.rep.snd jW) :=
      pullbackSnd_denseRange (jZ ≫ cph) ht jW hjW hgdense
    have hsymSurj : Function.Surjective (hjW.rep.symmetry (g := jZ ≫ cph) ht.rep) :=
      (Scheme.Hom.homeomorph (hjW.rep.symmetry (g := jZ ≫ cph) ht.rep)).surjective
    have hfeq : ⇑(hjW.rep.symmetry (g := jZ ≫ cph) ht.rep ≫ ht.rep.snd jW) =
        ⇑(ht.rep.snd jW) ∘ ⇑(hjW.rep.symmetry (g := jZ ≫ cph) ht.rep) :=
      funext fun x => Scheme.Hom.comp_apply _ _ x
    unfold DenseRange at hdenseOther ⊢
    rw [← hjW.rep.symmetry_snd (g := jZ ≫ cph) ht.rep, hfeq, Set.range_comp,
      hsymSurj.range_eq, Set.image_univ]
    exact hdenseOther
  haveI : Nonempty U := hidense.nonempty
  have hUint : IsIntegral U := isIntegral_of_isOpenImmersion i
  exact ⟨U, i, j, hchart, hiopen, hidense, hjopen, hjdense, hUint⟩

end HodgeAtoms.Stack
