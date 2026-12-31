module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.etale_atlas_local_model
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- A target-local scheme property of etale charts of prestable families descends
to the composite of any etale atlas with the structure map of the actual space. -/
@[blueprint "atlas_property_of_fppf_prestable_models"]
theorem atlas_property_of_fppf_prestable_models
    (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange]
    [Q.IsLocalAtTarget Scheme.fppfPrecoverage]
    (hQ : ∀ {S : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S n)
      {Y : Scheme.{u}} (c : Y ⟶ P.total), Etale c → Q (c ≫ P.toBase))
    {n : ℕ} {T : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}}
    (f : ∀ i, U i ⟶ T) (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (X : SchemePresheaf.{u}) (π : X ⟶ yoneda.obj T)
    (F : ∀ i, MarkedCurveFamily (U i) n) (a : ∀ i, (F i).space.left.obj ⟶ X)
    (ha : ∀ i, IsPullback (a i) (F i).space.hom.hom π (yoneda.map (f i)))
    {A : Scheme.{u}} (a₀ : yoneda.obj A ⟶ X) (ha₀ : Spaces.EtaleAtlas a₀)
    (r : A ⟶ T) (hr : a₀ ≫ π = yoneda.map r) : Q r := by
  classical
  have : Scheme.fppfPrecoverage.{u}.HasIsos := Scheme.hasIsos_fppfPrecoverage
  have : Scheme.etalePrecoverage.{u}.IsStableUnderBaseChange :=
    @Scheme.instIsStableUnderBaseChangePrecoverageOfIsJointlySurjectivePreservingOfIsStableUnderBaseChange
      @Etale.{u} (Scheme.isJointlySurjectivePreserving _) inferInstance
  have hle : Scheme.etalePrecoverage.{u} ≤ Scheme.fppfPrecoverage :=
    Scheme.precoverage_mono fun _ _ _ _ => ⟨inferInstance, inferInstance⟩
  rw [Scheme.fppfTopology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition]
    at hcover
  obtain ⟨R, hR, hRle⟩ := hcover
  rw [Precoverage.mem_iff_exists_zeroHypercover] at hR
  obtain ⟨𝒞, rfl⟩ := hR
  have hfac : ∀ k : 𝒞.I₀, ∃ (i : ι) (g : 𝒞.X k ⟶ U i), 𝒞.f k = g ≫ f i := by
    intro k
    exact (Sieve.mem_ofArrows_iff U f _).mp (hRle _ _ (Presieve.ofArrows.mk k))
  choose idx g hg using hfac
  choose 𝒰 h𝒰 using fun k => (F (idx k)).etaleLocally
  let 𝒟 (k : 𝒞.I₀) : Scheme.Cover Scheme.fppfPrecoverage (𝒞.X k) :=
    { toPreZeroHypercover := ((𝒰 k).pullback₁ (g k)).toPreZeroHypercover
      mem₀ := hle _ ((𝒰 k).pullback₁ (g k)).mem₀ }
  apply MorphismProperty.IsLocalAtTarget.of_zeroHypercover (P := Q) (𝒞.bind 𝒟)
  intro ki
  change (Σ k : 𝒞.I₀, (𝒰 k).I₀) at ki
  obtain ⟨k, i⟩ := ki
  obtain ⟨P, e₀, he₀, -⟩ := h𝒰 k i
  let q : (F (idx k)).space.left.obj ⟶ yoneda.obj (U (idx k)) :=
    (F (idx k)).space.hom.hom
  let e : pullback q (yoneda.map ((𝒰 k).f i)) ≅ yoneda.obj P.total := e₀
  have he : e.hom ≫ yoneda.map P.toBase = pullback.snd q (yoneda.map ((𝒰 k).f i)) := he₀
  have he' : e.inv ≫ pullback.snd q (yoneda.map ((𝒰 k).f i)) = yoneda.map P.toBase := by
    rw [← he, e.inv_hom_id_assoc]
  have hP : IsPullback (e.inv ≫ pullback.fst q (yoneda.map ((𝒰 k).f i)))
      (yoneda.map P.toBase) q (yoneda.map ((𝒰 k).f i)) := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ e.symm rfl he'
    rw [Category.assoc, pullback.condition, ← Category.assoc, he']
  let c := pullback.fst (g k) ((𝒰 k).f i)
  let d := pullback.snd (g k) ((𝒰 k).f i)
  let ρ := c ≫ 𝒞.f k
  let P' := P.pullback d
  let b : yoneda.obj P'.total ⟶ X := yoneda.map (pullback.fst P.toBase d) ≫
    e.inv ≫ pullback.fst q (yoneda.map ((𝒰 k).f i)) ≫ a (idx k)
  have hbase : yoneda.map d ≫ (yoneda.map ((𝒰 k).f i) ≫ yoneda.map (f (idx k))) =
      yoneda.map ρ := by
    simp only [← yoneda.map_comp]
    apply congrArg yoneda.map
    change d ≫ ((𝒰 k).f i ≫ f (idx k)) = c ≫ 𝒞.f k
    rw [hg k, ← Category.assoc, ← pullback.condition, Category.assoc]
  have hb : IsPullback b (yoneda.map P'.toBase) π (yoneda.map ρ) := by
    have hh := ((IsPullback.of_hasPullback P.toBase d).map yoneda).paste_horiz
      (hP.paste_horiz (ha (idx k)))
    rw [hbase] at hh
    exact hh
  obtain ⟨j, hj, hjet, -⟩ := etaleAtlas_localModel π a₀ ha₀ r hr ρ P'.toBase b hb
  change Q (pullback.snd r ρ)
  rw [← hj]
  exact hQ P' j hjet

end HodgeAtoms.Stack
