module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

/-! # Chart-image openness and dense pullback projections

Public forms of the open-immersion chart lemmas used by represented common opens and by
localization of common charts. -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Scheme-points of `V` and `U` agree in `M` exactly when one pullback point maps to both. -/
theorem schemePoints_eq_pullback {M : SchemePresheaf.{u}} {V U : Scheme.{u}}
    (g : yoneda.obj V ⟶ M) (hg : (@IsOpenImmersion).presheaf g)
    (u : yoneda.obj U ⟶ M) (y : V) (z : U) :
    Points.map g (schemePoint V y) = Points.map u (schemePoint U z) ↔
      ∃ p : hg.rep.pullback u, hg.rep.fst' u p = y ∧ hg.rep.snd u p = z := by
  constructor
  · intro heq
    let xy : Spec (V.residueField y) ⟶ V := V.fromSpecResidueField y
    let xz : Spec (U.residueField z) ⟶ U := U.fromSpecResidueField z
    obtain ⟨L, hL, i, k, he⟩ := (points_mk_eq_iff (X := M)
      (a := ⟨Spec (V.residueField y), ⟨V.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        g.app _ xy⟩)
      (b := ⟨Spec (U.residueField z), ⟨U.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        u.app _ xz⟩)).1 (by simpa only [schemePoint_eq, Points.map_mk, xy, xz] using heq)
    have hEq : g.app (op L) (i ≫ xy) = u.app (op L) (k ≫ xz) := by
      calc g.app (op L) (i ≫ xy)
          = g.app (op L) ((yoneda.obj V).map i.op xy) := by simp
        _ = M.map i.op (g.app _ xy) := by
            simpa using (g.naturality_apply i.op xy)
        _ = M.map k.op (u.app _ xz) := he
        _ = u.app (op L) ((yoneda.obj U).map k.op xz) := by
            simpa using (u.naturality_apply k.op xz).symm
        _ = u.app (op L) (k ≫ xz) := by simp
    have hnat : yoneda.map (i ≫ xy) ≫ g = yoneda.map (k ≫ xz) ≫ u := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
      exact hEq
    let ℓ : L ⟶ hg.rep.pullback u := hg.rep.lift' (i ≫ xy) (k ≫ xz) hnat
    let pt : L := Classical.choice (isSpecOfField_subsingleton hL).2
    refine ⟨ℓ pt, ?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply ℓ (hg.rep.fst' u), hg.rep.lift'_fst (i ≫ xy) (k ≫ xz) hnat,
        Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply y (i pt)
    · rw [← Scheme.Hom.comp_apply ℓ (hg.rep.snd u), hg.rep.lift'_snd (i ≫ xy) (k ≫ xz) hnat,
        Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply z (k pt)
  · rintro ⟨p, hpy, hpz⟩
    have hw : yoneda.map (hg.rep.fst' u) ≫ g = yoneda.map (hg.rep.snd u) ≫ u := by
      simpa [hg.rep.map_fst' u] using hg.rep.w u
    calc Points.map g (schemePoint V y)
        = Points.map g (schemePoint V (hg.rep.fst' u p)) := by rw [hpy]
      _ = Points.map g (Points.map (yoneda.map (hg.rep.fst' u))
          (schemePoint (hg.rep.pullback u) p)) := by rw [← schemePoint_map]
      _ = Points.map u (schemePoint U (hg.rep.snd u p)) := by
          rw [← pointsMap_comp, hw, pointsMap_comp, schemePoint_map]
      _ = Points.map u (schemePoint U z) := by rw [hpz]

/-- The chart image of an open of a representable open immersion is open in `|M|`. -/
theorem chartImage_isOpen {M : SchemePresheaf.{u}} {V : Scheme.{u}}
    (g : yoneda.obj V ⟶ M) (hg : (@IsOpenImmersion).presheaf g)
    {W : Set V} (hW : IsOpen W) :
    IsOpen ((fun y : V => Points.map g (schemePoint V y)) '' W) := by
  rw [isOpen_iSup_iff]
  intro U
  rw [isOpen_iSup_iff]
  intro u
  rw [isOpen_coinduced]
  have hset :
      (fun z : U => Points.map u (schemePoint U z)) ⁻¹'
          ((fun y : V => Points.map g (schemePoint V y)) '' W) =
        hg.rep.snd u '' (hg.rep.fst' u ⁻¹' W) := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hyW, hyz⟩ := hz
      obtain ⟨p, hpy, hpz⟩ := (schemePoints_eq_pullback g hg u y z).1 hyz
      refine ⟨p, ?_, hpz⟩
      rw [Set.mem_preimage, hpy]
      exact hyW
    · intro hz
      obtain ⟨p, hp, rfl⟩ := hz
      refine ⟨hg.rep.fst' u p, hp, ?_⟩
      exact (schemePoints_eq_pullback g hg u (hg.rep.fst' u p) (hg.rep.snd u p)).2 ⟨p, rfl, rfl⟩
  rw [hset]
  have hpre : IsOpen (hg.rep.fst' u ⁻¹' W) := hW.preimage (hg.rep.fst' u).continuous
  have hsnd : IsOpenImmersion (hg.rep.snd u) := hg.property_snd u
  exact (hg.rep.snd u).isOpenEmbedding.isOpenMap _ hpre

/-- The pullback projection onto the second representable open is dense when the first is. -/
theorem pullbackSnd_denseRange {M : SchemePresheaf.{u}} {A B : Scheme.{u}}
    (f : yoneda.obj B ⟶ M) (hf : (@IsOpenImmersion).presheaf f)
    (g : yoneda.obj A ⟶ M) (hg : (@IsOpenImmersion).presheaf g)
    (hd : DenseRange (Points.map f)) :
    DenseRange (hf.rep.snd g) := by
  unfold DenseRange at hd ⊢
  rw [dense_iff_inter_open]
  intro W hW hWne
  have hopen : IsOpen ((fun y : A => Points.map g (schemePoint A y)) '' W) :=
    chartImage_isOpen g hg hW
  have hne : ((fun y : A => Points.map g (schemePoint A y)) '' W).Nonempty := by
    obtain ⟨y, hy⟩ := hWne
    exact ⟨Points.map g (schemePoint A y), ⟨y, hy, rfl⟩⟩
  obtain ⟨q, hqf, hqimg⟩ := hd.exists_mem_open hopen hne
  obtain ⟨y, hyW, rfl⟩ := hqimg
  refine ⟨y, hyW, ?_⟩
  rw [← chartPreimage_eq_sndRange f hf.rep g]
  exact hqf

end HodgeAtoms.Stack
