module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus.api.mem_iff
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_source_curve_iso
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_stabilize_marks

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

local notation "Pt" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => Over.mk (𝟙 Pt)

theorem seidelPointDegree (Y : Over Pt) {n : ℕ}
    (ξ : MarkedMapObject Y.hom (𝟙 Pt) n)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y)) :
    letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
    markedMapDegreeLocus Y.left Y.hom n pt₀ inferInstance ξ β = Set.univ ↔
      markedMapFibreDegree Y.left Y.hom n ξ = β := by
  let : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
  let s : ComplexPoint pt₀ := 𝟙 _
  have hid := (Cat.Hom.toNatIso ((markedMapSlicePseudofunctor Y.hom n).mapId
    (.mk (Opposite.op pt₀)))).app ξ
  have hi := markedMapFibreDegree_eq_of_iso Y.left Y.hom n hid
  constructor
  · intro h
    have hmem : s.underlying ∈ markedMapDegreeLocus Y.left Y.hom n pt₀ inferInstance ξ β := by
      rw [h]; exact Set.mem_univ _
    obtain ⟨_, _, hs, hZ⟩ := (mem_markedMapDegreeLocus_iff Y.left Y.hom n pt₀ inferInstance ξ β _).mp hmem
    exact hi.symm.trans (hZ s hs)
  · intro h
    apply Set.eq_univ_of_forall
    intro t
    refine (mem_markedMapDegreeLocus_iff Y.left Y.hom n pt₀ inferInstance ξ β t).mpr
      ⟨connectedComponent t, ⟨t, rfl⟩, mem_connectedComponent, ?_⟩
    intro x _
    have hx : x = s := by
      apply Over.OverMorphism.ext
      have hh := Over.w x
      change x.left ≫ 𝟙 Pt = 𝟙 Pt at hh
      exact (Category.comp_id _).symm.trans hh
    subst x
    exact hi.trans h

theorem seidelReindexDegree (Y : Over Pt) {n m : ℕ}
    (ξ : MarkedMapObject Y.hom (𝟙 Pt) n) (e : Fin m ↪ Fin n) :
    markedMapFibreDegree Y.left Y.hom m ⟨⟨ξ.of.obj.reindex e, ξ.of.property⟩⟩ =
      markedMapFibreDegree Y.left Y.hom n ξ :=
  markedMapFibreDegree_eq_of_source_curve_iso Y.left Y.hom m n
    (η := ⟨⟨ξ.of.obj.reindex e, ξ.of.property⟩⟩) (η' := ξ) (Iso.refl _) (Category.id_comp _)

/-- Retain the fibre class and all original evaluations when adding stabilizing marks. -/
@[blueprint "HodgeAtoms.seidelStableExtension"]
theorem seidelStableExtension (Y : Over Pt) [LocallyOfFiniteType Y.hom] {n : ℕ}
    (F : PrestableMap (Limits.pullback.snd Y.hom (𝟙 Pt)) n)
    (hF : GenusZero F.curve.toBase)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y))
    (hd : markedMapFibreDegree Y.left Y.hom n ⟨⟨F, hF⟩⟩ = β) :
    letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
    ∃ (r : ℕ) (W : GenusZeroStableMap Y (n+r) β pt₀),
      ∀ i, W.toStableMap.obj.of.obj.ev (Fin.castAdd r i) = F.ev i := by
  let : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 Pt))
  obtain ⟨r, W, h, hs⟩ := seidelStabilizeMarks F
  subst F
  let ξ : MarkedMapObject Y.hom (𝟙 Pt) (n+r) := ⟨⟨W, hF⟩⟩
  have hξ : markedMapFibreDegree Y.left Y.hom (n+r) ξ = β :=
    (seidelReindexDegree Y ξ (Fin.castAddEmb r)).symm.trans hd
  exact ⟨r, ⟨⟨ξ, stableMapObjectProperty_prop_iff.mpr hs⟩,
    (seidelPointDegree Y ξ β).mpr hξ⟩, fun i => (W.reindex_ev (Fin.castAddEmb r) i).symm⟩

end HodgeAtoms
