module
public import HodgeAtoms.Nodes.«ROOT».nonempty.general_nonrational.blowup.relative_proj.gluing
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {Y : Scheme.{u}} (A : QuasiCoherentGradedAlgebra Y)

/-- Bridge between the gluing datum over all affine inclusions (`relativeGluingData`) and the
library's datum `CategoryTheory.CommMon.relativeProjGluingData` over the affine Zariski site
(basic-open inclusions): the charts over each affine open are the same scheme, and the glued
scheme is the library's relative `Proj` over `Y`, compatibly with every chart. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.relative_gluing_datum.library_bridge"]
theorem relativeGluingData_library_bridge :
    (∀ U : Y.AffineZariskiSite,
      (relativeGluingData A).functor.obj ⟨U.1, U.2⟩ = A.obj.relativeProjGluingData.functor.obj U) ∧
    ∃ e : (relativeGluingData A).glued ≅ A.obj.relativeProj,
      e.hom ≫ A.obj.relativeProjToBase = (relativeGluingData A).toBase ∧
      ∀ U : Y.AffineZariskiSite,
        colimit.ι (relativeGluingData A).functor ⟨U.1, U.2⟩ ≫ e.hom =
          colimit.ι A.obj.relativeProjGluingData.functor U := by
  refine ⟨fun U => rfl, ?_⟩
  let D := relativeGluingData A
  let L := A.obj.relativeProjGluingData
  let toSite : Y.affineOpens → Y.AffineZariskiSite := fun W => ⟨W.1, W.2⟩
  have le_of : ∀ {U V : Y.AffineZariskiSite} (_ : U ⟶ V),
      (⟨U.1, U.2⟩ : Y.affineOpens) ≤ ⟨V.1, V.2⟩ :=
    fun i => Scheme.AffineZariskiSite.toOpens_mono i.le
  -- the library's transition maps are ours
  have map_eq : ∀ {U V : Y.AffineZariskiSite} (i : U ⟶ V),
      L.functor.map i = D.functor.map (homOfLE (le_of i)) := fun i => by
    rw [CommMon.relativeProjGluingData_functor_map]
    exact AlgebraicGeometry.Proj.map_congr (congrArg A.obj.restrictGradedSectionsGradedHom
      (Subsingleton.elim _ _)) _ _
  let chart : ∀ U : Y.AffineZariskiSite, L.functor.obj U ⟶ D.glued :=
    fun U => colimit.ι D.functor (⟨U.1, U.2⟩ : Y.affineOpens)
  have chart_w : ∀ {U V : Y.AffineZariskiSite} (i : U ⟶ V),
      L.functor.map i ≫ chart V = chart U := fun i => by
    rw [map_eq]
    exact colimit.w D.functor (homOfLE (le_of i))
  let φ : A.obj.relativeProj ⟶ D.glued :=
    colimit.desc L.functor
      (Cocone.mk D.glued
        { app := chart
          naturality := fun U V i => (chart_w i).trans (Category.comp_id _).symm })
  have ι_φ : ∀ U : Y.AffineZariskiSite, colimit.ι L.functor U ≫ φ = chart U :=
    fun U => colimit.ι_desc _ _
  have φ_toBase : φ ≫ D.toBase = A.obj.relativeProjToBase := by
    refine colimit.hom_ext (F := L.functor) (fun U => ?_)
    calc _ = (colimit.ι L.functor U ≫ φ) ≫ D.toBase := (Category.assoc _ _ _).symm
      _ = chart U ≫ D.toBase := by rw [ι_φ]
      _ = _ := (Scheme.Cover.RelativeGluingData.ι_toBase D _).trans
          (Scheme.Cover.RelativeGluingData.ι_toBase L U).symm
  have isPullback_chart : ∀ W : Y.affineOpens,
      IsPullback (P := D.functor.obj W) (colimit.ι L.functor (toSite W))
        (𝟙 (D.functor.obj W)) φ (colimit.ι D.functor W) := fun W => by
    have t := (D.isPullback_natTrans_ι_toBase W).flip
    have s := (A.obj.isPullback_relativeProjCover (toSite W)).flip
    have e1 : Proj.toSpecCoeff (A.obj.gradedSectionsGrading (toSite W).toOpens) ≫
        (toSite W).2.isoSpec.inv = D.natTrans.app W := rfl
    have e2 : A.obj.relativeProjCover.f (toSite W) =
        (colimit.ι L.functor (toSite W) : D.functor.obj W ⟶ A.obj.relativeProj) := rfl
    have e3 : (toSite W).toOpens.ι = Y.directedAffineCover.f W := rfl
    rw [e1, e2, e3, ← φ_toBase] at s
    refine IsPullback.of_bot (C := Scheme.{u}) (v₁₁ := 𝟙 (D.functor.obj W))
      (v₂₁ := D.natTrans.app W) (v₂₂ := D.toBase) (h₃₁ := Y.directedAffineCover.f W) ?_ ?_ t
    · have e : (𝟙 (D.functor.obj W) ≫
          (D.natTrans.app W : D.functor.obj W ⟶ Y.directedAffineCover.X W)) =
          D.natTrans.app W := Category.id_comp _
      erw [e]
      exact s
    · exact (ι_φ _).trans (Category.id_comp _).symm
  have hφ : IsIso φ := by
    rw [← MorphismProperty.isomorphisms.iff,
      IsZariskiLocalAtTarget.iff_of_openCover (P := MorphismProperty.isomorphisms Scheme)
        D.cover]
    intro W
    have h := isPullback_chart W
    rw [MorphismProperty.isomorphisms.iff]
    change IsIso (pullback.snd φ (colimit.ι D.functor W))
    have hi : IsIso (h.isoPullback.inv ≫ 𝟙 (D.functor.obj W)) := inferInstance
    rwa [h.isoPullback_inv_snd] at hi
  refine ⟨(asIso φ).symm, ?_, fun U => ?_⟩
  · simp only [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq]
    exact φ_toBase.symm
  · exact (IsIso.comp_inv_eq _).mpr (ι_φ U).symm

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
