module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- Refine the given fppf marked models by their etale scheme charts and pull
those pointed families back to the requested base. All cartesian maps are retained. -/
private theorem exists_pointed_fppf_models {n : ℕ} {T : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (X : SchemePresheaf.{u}) (π : X ⟶ yoneda.obj T) (s : Fin n → (yoneda.obj T ⟶ X))
    (hs : ∀ j, s j ≫ π = 𝟙 _) (F : ∀ i, MarkedCurveFamily (U i) n)
    (a : ∀ i, (F i).space.left.obj ⟶ X)
    (ha : ∀ i, IsPullback (a i) (F i).space.hom.hom π (yoneda.map (f i)))
    (ha_marking : ∀ i j, ((F i).marking j).hom ≫ a i = yoneda.map (f i) ≫ s j)
    {W Z : Scheme.{u}} (w : W ⟶ T) (z : Z ⟶ W) (b : yoneda.obj Z ⟶ X)
    (hb : IsPullback b (yoneda.map z) π (yoneda.map w))
    (σ : Fin n → (W ⟶ Z)) (hσ : ∀ j, σ j ≫ z = 𝟙 W)
    (hmark : ∀ j, yoneda.map (σ j) ≫ b = yoneda.map w ≫ s j) :
    ∃ 𝒱 : Scheme.Cover.{u + 1} Scheme.fppfPrecoverage W, ∀ k : 𝒱.I₀,
      ∃ (P : PointedPrestableFamily (𝒱.X k) n) (c : P.total ⟶ Z),
        IsPullback c P.toBase z (𝒱.f k) ∧
        ∀ j, P.marking j ≫ c = 𝒱.f k ≫ σ j := by
  classical
  have : Scheme.fppfPrecoverage.{u}.HasIsos := Scheme.hasIsos_fppfPrecoverage
  have : Scheme.etalePrecoverage.{u}.IsStableUnderBaseChange :=
    @Scheme.instIsStableUnderBaseChangePrecoverageOfIsJointlySurjectivePreservingOfIsStableUnderBaseChange
      @Etale.{u} (Scheme.isJointlySurjectivePreserving _) inferInstance
  have hle : Scheme.etalePrecoverage.{u} ≤ Scheme.fppfPrecoverage :=
    Scheme.precoverage_mono fun _ _ _ _ => ⟨inferInstance, inferInstance⟩
  have hcov := Scheme.fppfTopology.pullback_stable w hcover
  rw [Scheme.fppfTopology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition]
    at hcov
  obtain ⟨R, hR, hRle⟩ := hcov
  rw [Precoverage.mem_iff_exists_zeroHypercover] at hR
  obtain ⟨𝒞, rfl⟩ := hR
  have hfac : ∀ k : 𝒞.I₀, ∃ (i : ι) (g : 𝒞.X k ⟶ U i),
      𝒞.f k ≫ w = g ≫ f i := by
    intro k
    have hk := hRle _ _ (Presieve.ofArrows.mk k)
    change Sieve.ofArrows U f (𝒞.f k ≫ w) at hk
    exact (Sieve.mem_ofArrows_iff U f _).mp hk
  choose idx g hg using hfac
  choose 𝒰 h𝒰 using fun k => (F (idx k)).etaleLocally
  let 𝒟 (k : 𝒞.I₀) : Scheme.Cover Scheme.fppfPrecoverage (𝒞.X k) :=
    { toPreZeroHypercover := ((𝒰 k).pullback₁ (g k)).toPreZeroHypercover
      mem₀ := hle _ ((𝒰 k).pullback₁ (g k)).mem₀ }
  refine ⟨𝒞.bind 𝒟, ?_⟩
  intro ki
  change (Σ k : 𝒞.I₀, (𝒰 k).I₀) at ki
  obtain ⟨k, i⟩ := ki
  obtain ⟨P, e₀, he₀, hm₀⟩ := h𝒰 k i
  let q : (F (idx k)).space.left.obj ⟶ yoneda.obj (U (idx k)) :=
    (F (idx k)).space.hom.hom
  let e : pullback q (yoneda.map ((𝒰 k).f i)) ≅ yoneda.obj P.total := e₀
  have he : e.hom ≫ yoneda.map P.toBase = pullback.snd q (yoneda.map ((𝒰 k).f i)) := he₀
  have hm (j : Fin n) : yoneda.map (P.marking j) ≫ e.inv ≫
      pullback.fst q (yoneda.map ((𝒰 k).f i)) =
      yoneda.map ((𝒰 k).f i) ≫ ((F (idx k)).marking j).hom := hm₀ j
  have he' : e.inv ≫ pullback.snd q (yoneda.map ((𝒰 k).f i)) = yoneda.map P.toBase := by
    rw [← he, e.inv_hom_id_assoc]
  have hP : IsPullback (e.inv ≫ pullback.fst q (yoneda.map ((𝒰 k).f i)))
      (yoneda.map P.toBase) q (yoneda.map ((𝒰 k).f i)) := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ e.symm rfl he'
    change (e.inv ≫ pullback.fst _ _) ≫ q = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, he']
  let c := pullback.fst (g k) ((𝒰 k).f i)
  let d := pullback.snd (g k) ((𝒰 k).f i)
  let ρ := c ≫ 𝒞.f k
  let Q := P.pullback d
  have hbase : yoneda.map d ≫ (yoneda.map ((𝒰 k).f i) ≫ yoneda.map (f (idx k))) =
      yoneda.map ρ ≫ yoneda.map w := by
    simp only [← yoneda.map_comp]
    apply congrArg yoneda.map
    calc
      d ≫ ((𝒰 k).f i ≫ f (idx k)) = c ≫ (g k ≫ f (idx k)) := by
        rw [← Category.assoc, ← pullback.condition, Category.assoc]
      _ = ρ ≫ w := by rw [← hg k]; simp only [ρ, Category.assoc]
  let m : yoneda.obj Q.total ⟶ X := yoneda.map (pullback.fst P.toBase d) ≫
    e.inv ≫ pullback.fst q (yoneda.map ((𝒰 k).f i)) ≫ a (idx k)
  have hbig : IsPullback m (yoneda.map Q.toBase) π (yoneda.map ρ ≫ yoneda.map w) := by
    have hh := ((IsPullback.of_hasPullback P.toBase d).map yoneda).paste_horiz
      (hP.paste_horiz (ha (idx k)))
    rw [hbase] at hh
    exact hh
  let l := hb.lift m (yoneda.map Q.toBase ≫ yoneda.map ρ)
    (by rw [hbig.w, Category.assoc])
  have hl₁ : l ≫ b = m := hb.lift_fst _ _ _
  have hl₂ : l ≫ yoneda.map z = yoneda.map Q.toBase ≫ yoneda.map ρ := hb.lift_snd _ _ _
  have hloc : IsPullback l (yoneda.map Q.toBase) (yoneda.map z) (yoneda.map ρ) :=
    .of_right (by rw [hl₁]; exact hbig) hl₂ hb
  let qZ := yoneda.preimage l
  have hqZ : yoneda.map qZ = l := yoneda.map_preimage _
  have hsq : IsPullback qZ Q.toBase z ρ := by
    apply IsPullback.of_map_of_faithful yoneda
    rw [hqZ]
    exact hloc
  refine ⟨Q, qZ, hsq, ?_⟩
  intro j
  change Q.marking j ≫ qZ = ρ ≫ σ j
  have hQmark : yoneda.map (Q.marking j) ≫ yoneda.map (pullback.fst P.toBase d) =
      yoneda.map d ≫ yoneda.map (P.marking j) :=
    (yoneda.map_comp (Q.marking j) (pullback.fst P.toBase d)).symm.trans
      ((congrArg yoneda.map (P.pullback_marking_fst d j)).trans (yoneda.map_comp _ _))
  let μ : yoneda.obj (U (idx k)) ⟶ (F (idx k)).space.left.obj :=
    ((F (idx k)).marking j).hom
  have hmj : yoneda.map (P.marking j) ≫ e.inv ≫
      pullback.fst q (yoneda.map ((𝒰 k).f i)) = yoneda.map ((𝒰 k).f i) ≫ μ := hm j
  have hμ : μ ≫ a (idx k) = yoneda.map (f (idx k)) ≫ s j := ha_marking (idx k) j
  apply yoneda.map_injective
  rw [yoneda.map_comp, yoneda.map_comp, hqZ]
  apply hb.hom_ext
  · rw [Category.assoc, hl₁]
    change yoneda.map (Q.marking j) ≫
      (yoneda.map (pullback.fst P.toBase d) ≫ e.inv ≫
        pullback.fst q (yoneda.map ((𝒰 k).f i)) ≫ a (idx k)) = _
    calc
      _ = yoneda.map d ≫ (yoneda.map (P.marking j) ≫ e.inv ≫
          pullback.fst q (yoneda.map ((𝒰 k).f i))) ≫ a (idx k) := by
        simpa only [Category.assoc] using congrArg
          (fun t => t ≫ e.inv ≫ pullback.fst q (yoneda.map ((𝒰 k).f i)) ≫ a (idx k)) hQmark
      _ = yoneda.map d ≫ yoneda.map ((𝒰 k).f i) ≫ μ ≫ a (idx k) := by
        simpa only [Category.assoc] using congrArg
          (fun t => yoneda.map d ≫ t ≫ a (idx k)) hmj
      _ = yoneda.map d ≫ yoneda.map ((𝒰 k).f i) ≫ yoneda.map (f (idx k)) ≫ s j := by
        simp only [Category.assoc, hμ]
      _ = (yoneda.map ρ ≫ yoneda.map w) ≫ s j := by
        simpa only [Category.assoc] using congrArg (fun t => t ≫ s j) hbase
      _ = (yoneda.map ρ ≫ yoneda.map (σ j)) ≫ b := by
        simp only [Category.assoc, hmark]
  · rw [Category.assoc, hl₂, ← Category.assoc, ← yoneda.map_comp,
      Q.marking_comp_toBase, yoneda.map_id, Category.id_comp]
    rw [Category.assoc, ← yoneda.map_comp, hσ, yoneda.map_id, Category.comp_id]

/-- The disjointness and smoothness of already lifted markings are fppf-local
properties. The prestable structure and section maps are given, not constructed here. -/
@[blueprint "marking_geometry_of_fppf_models"]
theorem marking_geometry_of_fppf_models {n : ℕ} {T : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (X : SchemePresheaf.{u}) (π : X ⟶ yoneda.obj T) (s : Fin n → (yoneda.obj T ⟶ X))
    (hs : ∀ j, s j ≫ π = 𝟙 _) (F : ∀ i, MarkedCurveFamily (U i) n)
    (a : ∀ i, (F i).space.left.obj ⟶ X)
    (ha : ∀ i, IsPullback (a i) (F i).space.hom.hom π (yoneda.map (f i)))
    (ha_marking : ∀ i j, ((F i).marking j).hom ≫ a i = yoneda.map (f i) ≫ s j)
    {W Z : Scheme.{u}} (w : W ⟶ T) (z : Z ⟶ W) (b : yoneda.obj Z ⟶ X)
    (hb : IsPullback b (yoneda.map z) π (yoneda.map w)) [PrestableFamily z]
    (σ : Fin n → (W ⟶ Z)) (hσ : ∀ j, σ j ≫ z = 𝟙 W)
    (hmark : ∀ j, yoneda.map (σ j) ≫ b = yoneda.map w ≫ s j) :
    (Pairwise fun i j => Disjoint (Set.range (σ i)) (Set.range (σ j))) ∧
      ∀ j, Set.range (σ j) ⊆ z.smoothLocus := by
  classical
  obtain ⟨𝒞, h𝒞⟩ := exists_pointed_fppf_models f hcover X π s hs F a ha ha_marking
    w z b hb σ hσ hmark
  choose P c hpb hm using h𝒞
  have hsurj : ∀ t : W, ∃ (k : 𝒞.I₀) (u : 𝒞.X k), 𝒞.f k u = t := by
    have hmem : 𝒞.presieve₀ ∈
        (Scheme.precoverage @Flat ⊓ Scheme.precoverage @LocallyOfFinitePresentation) W := by
      simpa only [Scheme.fppfPrecoverage_eq_inf] using 𝒞.mem₀
    exact ((Scheme.presieve₀_mem_precoverage_iff _).mp hmem.1).1
  have hsection (k : 𝒞.I₀) (j : Fin n) :
      IsPullback ((P k).marking j) (𝒞.f k) (c k) (σ j) :=
    .of_right (by
      simpa only [(P k).marking_comp_toBase, hσ] using IsPullback.id_horiz (𝒞.f k))
      (hm k j) (hpb k).flip
  have hrange (k : 𝒞.I₀) (j : Fin n) :
      Set.range ((P k).marking j) = (c k) ⁻¹' Set.range (σ j) := by
    simpa only [Set.preimage_univ, Set.image_univ] using
      Scheme.image_preimage_eq_of_isPullback (hsection k j).flip Set.univ
  constructor
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨k, u, hu⟩ := hsurj (z x)
    obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback (hpb k) x u hu.symm
    have hi : y ∈ Set.range ((P k).marking i) := by
      rw [hrange]
      change c k y ∈ Set.range (σ i)
      rwa [hy]
    have hj : y ∈ Set.range ((P k).marking j) := by
      rw [hrange]
      change c k y ∈ Set.range (σ j)
      rwa [hy]
    exact Set.disjoint_left.mp ((P k).pairwise_disjoint_range hij) hi hj
  · intro j x hx
    obtain ⟨t, rfl⟩ := hx
    obtain ⟨k, u, hu⟩ := hsurj t
    have hsm := (P k).range_marking_subset_smoothLocus j ⟨u, rfl⟩
    rw [Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback (hpb k)
      (Or.inl (inferInstance : Flat z))] at hsm
    change c k ((P k).marking j u) ∈ z.smoothLocus at hsm
    rw [← Scheme.Hom.comp_apply, hm, Scheme.Hom.comp_apply, hu] at hsm
    exact hsm

end HodgeAtoms.Stack
