module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.representable_immersion_of_fibres

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.AffineScheme

import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import StacksFrontier.AlgebraicGeometry.Descent.ClosedSubschemeLocalRepresentatives
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FromLocalAtSource
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Coverings
import StacksFrontier.AlgebraicGeometry.Topologies.Fpqc.CoveringFamily
import StacksFrontier.CategoryTheory.Sites.Representable.EffectiveEpiFamily
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Cancellation

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- A pullback-stable property of maps into U which descends under jointly surjective étale families is represented by an immersion if it is represented by closed immersions over an étale family covering the images of all maps with the property. -/
theorem etaleLocal_closedPieces_immersion
    {U : Scheme.{u}} (Φ : ∀ V : Scheme.{u}, (V ⟶ U) → Prop)
    (hloc :
      (∀ (V W : Scheme.{u}) (a : V ⟶ U) (f : W ⟶ V), Φ V a → Φ W (f ≫ a)) ∧
      (∀ (V : Scheme.{u}) (a : V ⟶ U) (ι : Type u) (W : ι → Scheme.{u}) (e : ∀ i, W i ⟶ V),
        (∀ i, Etale (e i)) → (∀ v : V, ∃ i, v ∈ Set.range (e i)) →
        (∀ i, Φ (W i) (e i ≫ a)) → Φ V a))
    (hcharts :
    ∃ (ι : Type u) (B : ι → Scheme.{u}) (e : ∀ j, B j ⟶ U),
      (∀ j, Etale (e j)) ∧
      (∀ (V : Scheme.{u}) (a : V ⟶ U), Φ V a → ∀ v : V, ∃ j, a v ∈ Set.range (e j)) ∧
      ∀ j, ∃ (Z : Scheme.{u}) (z : Z ⟶ B j), IsClosedImmersion z ∧
        ∀ (V : Scheme.{u}) (a : V ⟶ B j), Φ V (a ≫ e j) ↔ ∃ w : V ⟶ Z, w ≫ z = a) :
    ∃ (O : U.Opens) (Z : Scheme.{u}) (z : Z ⟶ O.toScheme), IsClosedImmersion z ∧
      ∀ (V : Scheme.{u}) (a : V ⟶ U), Φ V a ↔ ∃ w : V ⟶ Z, w ≫ z ≫ O.ι = a := by
  classical
  obtain ⟨ι, B, e, he, hcover, hlocal⟩ := hcharts
  have hlocalEx : ∀ j, ∃ Z : Scheme.{u}, ∃ z : Z ⟶ B j,
      IsClosedImmersion z ∧ ∀ (V : Scheme.{u}) (a : V ⟶ B j),
        Φ V (a ≫ e j) ↔ ∃ w : V ⟶ Z, w ≫ z = a := hlocal
  choose Zs h1 using hlocalEx
  choose zs h2 using h1
  have hzs (j) : IsClosedImmersion (zs j) := (h2 j).1
  have hrep (j) : ∀ (V : Scheme.{u}) (a : V ⟶ B j),
      Φ V (a ≫ e j) ↔ ∃ w : V ⟶ Zs j, w ≫ zs j = a := (h2 j).2
  let O : U.Opens := ⨆ j, ⟨Set.range (e j), by
    haveI : Flat (e j) := (Etale.iff_flat_and_formallyUnramified.mp (he j)).1
    haveI : LocallyOfFinitePresentation (e j) :=
      (Etale.iff_flat_and_formallyUnramified.mp (he j)).2.2
    haveI : UniversallyOpen (e j) := UniversallyOpen.of_flat (e j)
    exact (Scheme.Hom.isOpenMap (e j)).isOpen_range⟩
  have hO_coe : (O : Set U) = ⋃ j, Set.range (e j) := by
    dsimp only [O]
    rw [TopologicalSpace.Opens.coe_iSup]
    rfl
  have hrange_e_subset (j) : Set.range (e j) ⊆ Set.range O.ι := by
    rw [Scheme.Opens.range_ι, hO_coe]
    intro x hx
    exact Set.mem_iUnion.mpr ⟨j, hx⟩
  let e' (j) : B j ⟶ O.toScheme := IsOpenImmersion.lift O.ι (e j) (hrange_e_subset j)
  have he'_fac (j) : e' j ≫ O.ι = e j :=
    IsOpenImmersion.lift_fac O.ι (e j) (hrange_e_subset j)
  have he'_etale (j) : Etale (e' j) := by
    haveI : Etale (e' j ≫ O.ι) := by
      rw [he'_fac j]
      exact he j
    exact Stacks.AlgebraicGeometry.Etale.of_comp_right (e' j) O.ι
  have he'_surj : ∀ x : O.toScheme, ∃ j, x ∈ Set.range (e' j) := by
    intro x
    have hxmem : O.ι x ∈ (O : Set U) := x.2
    rw [hO_coe] at hxmem
    rw [Set.mem_iUnion] at hxmem
    obtain ⟨j, hxj⟩ := hxmem
    rw [Set.mem_range] at hxj
    obtain ⟨b, hb⟩ := hxj
    refine ⟨j, ?_⟩
    rw [Set.mem_range]
    refine ⟨b, ?_⟩
    apply Subtype.ext
    have h := congrArg (fun f : B j ⟶ U => f b) (he'_fac j)
    have h1 : O.ι (e' j b) = O.ι x := by
      simpa [hb] using h
    exact h1
  let Ψ : Over O.toScheme → Prop := fun A => Φ A.left (A.hom ≫ O.ι)
  have hΨ_pull : Stacks.AlgebraicGeometry.ClosedSubschemeDescent.IsStableUnderPullback Ψ := by
    intro A B f hB
    dsimp only [Ψ] at hB ⊢
    rw [← Over.w f, Category.assoc]
    exact hloc.1 B.left A.left (B.hom ≫ O.ι) f.left hB
  let W : ∀ j, Over (B j) := fun j => Over.mk (zs j)
  haveI hWclosed : ∀ j, IsClosedImmersion (W j).hom := by
    intro j
    exact hzs j
  have hlocal_rep : ∀ j (T : Over (B j)),
      Ψ ((Over.map (e' j)).obj T) ↔ Nonempty (T ⟶ W j) := by
    intro j T
    have hmap : Ψ ((Over.map (e' j)).obj T) = Φ T.left ((T.hom ≫ e' j) ≫ O.ι) := rfl
    rw [hmap, Category.assoc, he'_fac j, hrep j T.left T.hom]
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨Over.homMk w hw⟩
    · rintro ⟨f⟩
      exact ⟨f.left, Over.w f⟩
  have hcov_etale : Presieve.ofArrows B e' ∈ Scheme.etalePrecoverage O.toScheme :=
    Stacks.AlgebraicGeometry.ofArrows_mem_etalePrecoverage_iff.mpr ⟨he'_surj, he'_etale⟩
  have hle_et_fppf : Scheme.etalePrecoverage.coverings ≤ Scheme.fppfPrecoverage.coverings :=
    Stacks.AlgebraicGeometry.Scheme.etalePrecoverage_le_fppfPrecoverage
  have hle_fppf_fpqc : Scheme.fppfPrecoverage.coverings ≤ Scheme.fpqcPrecoverage.coverings :=
    AlgebraicGeometry.Scheme.fppfPrecoverage_le_fpqcPrecoverage
  have hcov_fppf : Presieve.ofArrows B e' ∈ Scheme.fppfPrecoverage O.toScheme :=
    (hle_et_fppf O.toScheme) hcov_etale
  have hcov_fpqc : Presieve.ofArrows B e' ∈ Scheme.fpqcPrecoverage O.toScheme :=
    (hle_fppf_fpqc O.toScheme) hcov_fppf
  obtain ⟨Z, hZclosed, hisos⟩ :=
    Stacks.AlgebraicGeometry.ClosedSubschemeDescent.exists_isClosedImmersion_of_localRepresentatives
      (P := O.toScheme) (Φ := Ψ) (I := ι) (U := B) (q := e') (W := W)
      hcov_fpqc hΨ_pull hlocal_rep
  let iso : ∀ j, (Over.pullback (e' j)).obj Z ≅ W j := fun j => Classical.choice (hisos j)
  have hΨZ : Ψ Z := by
    refine hloc.2 Z.left (Z.hom ≫ O.ι) ι
      (fun j => pullback Z.hom (e' j))
      (fun j => pullback.fst Z.hom (e' j)) ?_ ?_ ?_
    · intro j
      haveI : Etale (e' j) := he'_etale j
      exact inferInstance
    · intro z
      obtain ⟨j, hj⟩ := he'_surj (Z.hom z)
      refine ⟨j, ?_⟩
      rw [AlgebraicGeometry.Scheme.Pullback.range_fst]
      simpa using hj
    · intro j
      have hZloc : Ψ ((Over.map (e' j)).obj ((Over.pullback (e' j)).obj Z)) :=
        (hlocal_rep j ((Over.pullback (e' j)).obj Z)).mpr ⟨(iso j).hom⟩
      have heq : ((pullback.snd Z.hom (e' j) ≫ e' j) ≫ O.ι) =
          pullback.fst Z.hom (e' j) ≫ (Z.hom ≫ O.ι) := by
        rw [← pullback.condition (f := Z.hom) (g := e' j), Category.assoc]
      dsimp only [Ψ] at hZloc
      have hZloc' : Φ (pullback Z.hom (e' j))
          ((pullback.snd Z.hom (e' j) ≫ e' j) ≫ O.ι) := hZloc
      rw [heq] at hZloc'
      exact hZloc'
  have hRepZ : ∀ T : Over O.toScheme, Ψ T ↔ Nonempty (T ⟶ Z) := by
    intro T
    constructor
    · intro hT
      dsimp only [Ψ] at hT
      let Tj : ι → Scheme.{u} := fun j => pullback T.hom (e' j)
      let q : ∀ j, Tj j ⟶ T.left := fun j => pullback.fst T.hom (e' j)
      let s : ∀ j, Tj j ⟶ B j := fun j => pullback.snd T.hom (e' j)
      have hq_cond (j) : q j ≫ T.hom = s j ≫ e' j := by
        dsimp only [q, s, Tj]
        exact pullback.condition
      have hexists_w : ∀ j, ∃ w : Tj j ⟶ Zs j, w ≫ zs j = s j := by
        intro j
        apply (hrep j (Tj j) (s j)).mp
        have h1 := hloc.1 T.left (Tj j) (T.hom ≫ O.ι) (q j) hT
        have heq : s j ≫ e j = q j ≫ (T.hom ≫ O.ι) := by
          dsimp only [s, q, Tj]
          rw [← he'_fac j, ← Category.assoc,
            ← pullback.condition (f := T.hom) (g := e' j), Category.assoc]
        rw [heq]
        exact h1
      choose u hu using hexists_w
      have hq_etale (j) : Etale (q j) := by
        dsimp only [q]
        haveI : Etale (e' j) := he'_etale j
        exact inferInstance
      have hq_surj : ∀ t : T.left, ∃ j, t ∈ Set.range (q j) := by
        intro t
        obtain ⟨j, hj⟩ := he'_surj (T.hom t)
        refine ⟨j, ?_⟩
        dsimp only [q]
        rw [AlgebraicGeometry.Scheme.Pullback.range_fst]
        simpa using hj
      have hcov_q_etale : Presieve.ofArrows Tj q ∈ Scheme.etalePrecoverage T.left :=
        Stacks.AlgebraicGeometry.ofArrows_mem_etalePrecoverage_iff.mpr ⟨hq_surj, hq_etale⟩
      have hcov_q_fppf : Presieve.ofArrows Tj q ∈ Scheme.fppfPrecoverage T.left :=
        (hle_et_fppf T.left) hcov_q_etale
      have hcov_q_fpqc : Presieve.ofArrows Tj q ∈ Scheme.fpqcPrecoverage T.left :=
        (hle_fppf_fpqc T.left) hcov_q_fppf
      have hFam : Stacks.IsFpqcCoveringFamily Tj q :=
        (Stacks.AlgebraicGeometry.ofArrows_mem_fpqcPrecoverage_iff_isFpqcCoveringFamily
          (X := Tj) q).mp hcov_q_fpqc
      have hsheafZ : Stacks.IsSheafConditionFor Tj q Z.left :=
        Stacks.isSheafConditionFor_of_isFpqcCovering Tj q hFam Z.left
      have hsheafO : Stacks.IsSheafConditionFor Tj q O.toScheme :=
        Stacks.isSheafConditionFor_of_isFpqcCovering Tj q hFam O.toScheme
      let uT (j) : (Over.pullback (e' j)).obj T ⟶ W j :=
        Over.homMk (u j) (by
          change u j ≫ zs j = pullback.snd T.hom (e' j)
          exact hu j)
      let v (j) : (Over.pullback (e' j)).obj T ⟶ (Over.pullback (e' j)).obj Z :=
        uT j ≫ (iso j).inv
      let w (j) : Tj j ⟶ Z.left := (v j).left ≫ pullback.fst Z.hom (e' j)
      have hw_struct (j) : w j ≫ Z.hom = q j ≫ T.hom := by
        have h := Over.w (v j)
        have hv : (v j).left ≫ pullback.snd Z.hom (e' j) =
            pullback.snd T.hom (e' j) := by
          simpa only [Over.pullback_obj_hom] using h
        calc
          w j ≫ Z.hom
              = ((v j).left ≫ pullback.fst Z.hom (e' j)) ≫ Z.hom := rfl
          _ = (v j).left ≫ (pullback.fst Z.hom (e' j) ≫ Z.hom) :=
                Category.assoc _ _ _
          _ = (v j).left ≫ (pullback.snd Z.hom (e' j) ≫ e' j) := by
                rw [pullback.condition (f := Z.hom) (g := e' j)]
          _ = ((v j).left ≫ pullback.snd Z.hom (e' j)) ≫ e' j :=
                (Category.assoc _ _ _).symm
          _ = pullback.snd T.hom (e' j) ≫ e' j := by rw [hv]
          _ = pullback.fst T.hom (e' j) ≫ T.hom :=
                (pullback.condition (f := T.hom) (g := e' j)).symm
          _ = q j ≫ T.hom := rfl
      have hcomp : ∀ i j,
          pullback.fst (q i) (q j) ≫ w i =
            pullback.snd (q i) (q j) ≫ w j := by
        intro i j
        haveI hmono : Mono Z.hom :=
          ((AlgebraicGeometry.IsClosedImmersion.iff_isFinite_and_mono Z.hom).mp hZclosed).2
        apply (cancel_mono Z.hom).mp
        calc
          (pullback.fst (q i) (q j) ≫ w i) ≫ Z.hom
              = pullback.fst (q i) (q j) ≫ (w i ≫ Z.hom) :=
                Category.assoc _ _ _
          _ = pullback.fst (q i) (q j) ≫ (q i ≫ T.hom) := by rw [hw_struct i]
          _ = (pullback.fst (q i) (q j) ≫ q i) ≫ T.hom :=
                (Category.assoc _ _ _).symm
          _ = (pullback.snd (q i) (q j) ≫ q j) ≫ T.hom := by
                rw [pullback.condition (f := q i) (g := q j)]
          _ = pullback.snd (q i) (q j) ≫ (q j ≫ T.hom) :=
                Category.assoc _ _ _
          _ = pullback.snd (q i) (q j) ≫ (w j ≫ Z.hom) := by rw [hw_struct j]
          _ = (pullback.snd (q i) (q j) ≫ w j) ≫ Z.hom :=
                (Category.assoc _ _ _).symm
      obtain ⟨w0, hw0⟩ := hsheafZ.2 w hcomp
      have hw0_struct : w0 ≫ Z.hom = T.hom := by
        refine hsheafO.1 (w0 ≫ Z.hom) T.hom ?_
        intro i
        calc
          q i ≫ (w0 ≫ Z.hom) = (q i ≫ w0) ≫ Z.hom :=
            (Category.assoc _ _ _).symm
          _ = w i ≫ Z.hom := by rw [hw0 i]
          _ = q i ≫ T.hom := hw_struct i
      exact ⟨Over.homMk w0 hw0_struct⟩
    · rintro ⟨f⟩
      change Φ T.left (T.hom ≫ O.ι)
      have hfz : f.left ≫ (Z.hom ≫ O.ι) = T.hom ≫ O.ι := by
        rw [← Category.assoc, Over.w f]
      rw [← hfz]
      exact hloc.1 Z.left T.left (Z.hom ≫ O.ι) f.left hΨZ
  refine ⟨O, Z.left, Z.hom, hZclosed, ?_⟩
  intro V a
  constructor
  · intro hΦa
    have hrange_a : Set.range a ⊆ Set.range O.ι := by
      intro x hx
      rw [Set.mem_range] at hx
      obtain ⟨v, hv⟩ := hx
      rw [← hv]
      obtain ⟨j, hj⟩ := hcover V a hΦa v
      rw [Set.mem_range] at hj
      obtain ⟨b, hb⟩ := hj
      rw [← hb]
      refine ⟨e' j b, ?_⟩
      have h := congrArg (fun f : B j ⟶ U => f b) (he'_fac j)
      simpa using h
    let a' : V ⟶ O.toScheme := IsOpenImmersion.lift O.ι a hrange_a
    have ha'_fac : a' ≫ O.ι = a := IsOpenImmersion.lift_fac O.ι a hrange_a
    have hΨT : Ψ (Over.mk a') := by
      change Φ V (a' ≫ O.ι)
      rw [ha'_fac]
      exact hΦa
    obtain ⟨f⟩ := (hRepZ (Over.mk a')).mp hΨT
    refine ⟨f.left, ?_⟩
    rw [← Category.assoc, Over.w f]
    exact ha'_fac
  · rintro ⟨w, hw⟩
    have hΨZ' : Ψ Z := (hRepZ Z).mpr ⟨𝟙 Z⟩
    have hpull := hloc.1 Z.left V (Z.hom ≫ O.ι) w hΨZ'
    rw [← hw]
    exact hpull

end HodgeAtoms
