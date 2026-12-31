module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.fine_moduli_scheme_of_framed_stable_maps_data
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import Mathlib.Data.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.isIso_map_of_degreeOne
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_graph_frame_scheme_equivariant_presentation.nonempty_point_fine_of_isIso_p1

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "CSch" => Over Base

/-- For a projective line with no marked points and degree one, the framed fine moduli scheme
has a complex point and every test point classifies a map which is an isomorphism. -/
@[blueprint "exists_point_isIso_of_p1"]
theorem exists_point_isIso_of_p1 (Y : CSch) (j : Y ⟶ (standardProjectiveO1 1).1)
    [IsClosedImmersion j.left] (hj : IsIso j.left)
    (hH : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Base),
      letI : (pullback Y.hom s).Over (Spec (.of K)) := ⟨pullback.snd Y.hom s⟩
      IsVeryAmple K (pullback Y.hom s)
        ((InvertibleSheaf.pullback (pullback.fst Y.hom s)).obj
          ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 1).2)))
    (d : ℕ) (hd : 3 ≤ 3 * d + 0) (hd1 : d = 1)
    (pol : StableMapPolarizationData Y
      ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 1).2) hH 0 d hd)
    (fine : FineModuliSchemeOfFramedStableMapsData Y
      ((InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 1).2) hH 0 d hd pol) :
    ∃ _p0 : (𝟙_ CSch) ⟶ fine.P,
      ∀ (S : CSch) (x : S ⟶ fine.P), IsIso (fine.pullbackObj S x).of.obj.map := by
  subst hd1
  obtain ⟨p0⟩ := nonempty_point_fine_of_isIso_p1 Y j hj hH hd pol fine
  have hfin := fine.finiteType
  have hqc := fine.quasiCompact
  have : IsLocallyNoetherian fine.P.left :=
    LocallyOfFiniteType.isLocallyNoetherian fine.P.hom
  have : CompactSpace fine.P.left := QuasiCompact.compactSpace_of_compactSpace fine.P.hom
  have : IsNoetherian fine.P.left := ⟨⟩
  have : IsIso j := by
    have : IsIso ((Over.forget _).map j) := hj
    exact isIso_of_reflects_iso j (Over.forget _)
  have huniv : IsIso fine.u_univ.of.obj.map :=
    isIso_map_of_degreeOne 1 Y j inferInstance rfl fine.P fine.u_univ.of.obj
      fine.u_univ.of.property fine.u_univ_stable (fun K _ _ s => fine.u_univ_degree K s)
  have hmap : ∀ (S : CSch) (x : S ⟶ fine.P), IsIso (fine.pullbackObj S x).of.obj.map := by
    intro S x
    let q : pullback Y.hom S.hom ⟶ pullback Y.hom fine.P.hom :=
      pullback.map _ _ _ _ (𝟙 _) x.left (𝟙 _) (by simp) (by simp [Over.w x])
    have hq1 : q ≫ pullback.fst Y.hom fine.P.hom = pullback.fst Y.hom S.hom :=
      (pullback.lift_fst _ _ _).trans (Category.comp_id _)
    have hq2 : q ≫ pullback.snd Y.hom fine.P.hom = pullback.snd Y.hom S.hom ≫ x.left :=
      pullback.lift_snd _ _ _
    have hbig : IsPullback (fine.pullbackCurveHom S x)
        ((fine.pullbackObj S x).of.obj.map ≫ pullback.snd Y.hom S.hom)
        (fine.u_univ.of.obj.map ≫ pullback.snd Y.hom fine.P.hom) x.left := by
      rw [(fine.pullbackObj S x).of.obj.w, fine.u_univ.of.obj.w]
      exact fine.pullbackCurve_isPullback S x
    have hbot : IsPullback q (pullback.snd Y.hom S.hom) (pullback.snd Y.hom fine.P.hom)
        x.left := by
      refine IsPullback.of_right (h₁₂ := pullback.fst Y.hom fine.P.hom)
        (v₁₃ := Y.hom) (h₂₂ := fine.P.hom) ?_ hq2 (IsPullback.of_hasPullback _ _)
      rw [hq1, Over.w x]
      exact IsPullback.of_hasPullback _ _
    have htop : fine.pullbackCurveHom S x ≫ fine.u_univ.of.obj.map =
        (fine.pullbackObj S x).of.obj.map ≫ q := by
      apply pullback.hom_ext
      · refine (Category.assoc _ _ _).trans ((fine.pullbackCurve_f S x).trans ?_)
        exact ((Category.assoc _ _ _).trans
          (congrArg ((fine.pullbackObj S x).of.obj.map ≫ ·) hq1)).symm
      · refine (Category.assoc _ _ _).trans (hbig.w.trans ?_)
        exact (Category.assoc _ _ _).trans (((congrArg
          ((fine.pullbackObj S x).of.obj.map ≫ ·) hq2.symm)).trans (Category.assoc _ _ _).symm)
    have hsq : IsPullback (fine.pullbackCurveHom S x) (fine.pullbackObj S x).of.obj.map
        fine.u_univ.of.obj.map q := IsPullback.of_bot hbig htop hbot
    exact hsq.isIso_snd_of_isIso huniv
  exact ⟨p0, hmap⟩

end HodgeAtoms
