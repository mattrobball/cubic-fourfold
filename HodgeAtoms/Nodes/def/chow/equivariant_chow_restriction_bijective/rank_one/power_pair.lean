module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import TauCeti.AlgebraicGeometry.GroupScheme.Isogeny.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.isogeny_power
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.power_affine
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.twist_pair
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.power
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.equivariant
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.descend
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.poincare_duality_smooth_targets.component_splitting.components_clopen.component_smooth_integral.isReduced_of_smooth

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "𝔸" J:max => (Over.mk (AffineSpace J S ↘ S) : Over S)
local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)
local notation "value" x:max => ConcreteCategory.hom (Iso.hom (Scheme.ΓSpecIso (CommRingCat.of ℂ))) x

/-- An open of affine space whose complex points are, in coordinates, exactly the nonzero vectors
contains precisely the complex points with some nonzero coordinate. -/
theorem mem_range_iff_coordinate_ne_zero {J : Type} {s : ℕ} {U : Over S} (ε : U ⟶ 𝔸 J)
    [IsOpenImmersion ε.left] (labels : J ≃ ULift (Fin 1) × ULift (Fin (s + 1)))
    (coords : ComplexPoint U ≃ 𝔼[s])
    (h : ∀ (u : ComplexPoint U) (j : Fin (s + 1)), (coords u).val j =
      value ((u ≫ ε).left.appTop (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩)))))
    (z : ComplexPoint (𝔸 J)) :
    z.left (IsLocalRing.closedPoint ℂ) ∈ Set.range ε.left ↔
      ∃ j : J, value (z.left.appTop (AffineSpace.coord S j)) ≠ 0 := by
  constructor
  · intro hz
    have hr : Set.range z.left ⊆ Set.range ε.left := by
      rintro _ ⟨x, rfl⟩
      obtain rfl : x = IsLocalRing.closedPoint ℂ :=
        Subsingleton.elim (α := PrimeSpectrum ℂ) x (IsLocalRing.closedPoint ℂ)
      exact hz
    let u : ComplexPoint U := Over.homMk (IsOpenImmersion.lift ε.left z.left hr) (by
      rw [← Over.w ε, ← Category.assoc, IsOpenImmersion.lift_fac]
      exact z.w)
    have hu : u ≫ ε = z := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    by_contra hn
    push Not at hn
    apply (coords u).property
    funext j
    rw [h, hu]
    exact hn _
  · rintro ⟨k, hk⟩
    let w : Fin (s + 1) → ℂ := fun j =>
      value (z.left.appTop (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))))
    have hw : w ≠ 0 := by
      intro h0
      obtain ⟨⟨⟨i⟩, ⟨j⟩⟩, rfl⟩ := labels.symm.surjective k
      obtain rfl := Fin.eq_zero i
      exact hk (congrFun h0 j)
    let u : ComplexPoint U := coords.symm ⟨w, hw⟩
    have hu : u ≫ ε = z := by
      apply Over.OverMorphism.ext
      apply AffineSpace.hom_ext
      · exact (u ≫ ε).w.trans z.w.symm
      · intro k
        obtain ⟨⟨⟨i⟩, ⟨j⟩⟩, rfl⟩ := labels.symm.surjective k
        obtain rfl := Fin.eq_zero i
        apply (ConcreteCategory.bijective_of_isIso
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).injective
        rw [← h, Equiv.apply_symm_apply]
    rw [← hu]
    exact ⟨u.left (IsLocalRing.closedPoint ℂ), rfl⟩

/-- The `n`-th power of all coordinates of a nonzero vector. -/
theorem exists_vector_power {s n : ℕ} (hn : 0 < n) :
    ∃ F : 𝔼[s] → 𝔼[s], (∀ z j, (F z).val j = z.val j ^ n) ∧
      ∀ (t : ℂˣ) z, F (t • z) = t ^ n • F z := by
  have h0 : ∀ z : 𝔼[s], (fun j => z.val j ^ n) ≠ 0 := by
    intro z h
    apply z.property
    funext j
    exact (pow_eq_zero_iff hn.ne').mp (congrFun h j)
  refine ⟨fun z => ⟨fun j => z.val j ^ n, h0 z⟩, fun _ _ => rfl, fun t z => ?_⟩
  apply Subtype.ext
  funext j
  change ((t : ℂ) * z.val j) ^ n = ((t ^ n : ℂˣ) : ℂ) * z.val j ^ n
  rw [mul_pow, Units.val_pow_eq_pow_val]

/-- For an isogeny `b` of the one-dimensional torus there are an automorphism `φ` of the torus and
a finite surjective self-map of the total space of a standard stable pair of positive level that is
equivariant along `b` followed by `φ`. -/
theorem exists_rankOnePowerSelf (b : T ⟶ T) (hb : TauCeti.GroupScheme.IsIsogeny b) (s : ℕ)
    (v d : ℤ) (hc : d - v < ((s + 1 : ℕ) : ℤ)) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    letI := a.pair.torsorObject.act
    ∃ (φ : T ≅ T) (i : a.pair.torsorObject.E ⟶ a.pair.torsorObject.E),
      γ[(T).X, a.pair.torsorObject.E] ≫ i =
        ((b ≫ φ.hom).hom.hom ⊗ₘ i) ≫ γ[(T).X, a.pair.torsorObject.E] ∧
      IsFinite i.left ∧ Surjective i.left := by
  intro a
  letI actV := a.pair.action
  letI act := a.pair.torsorObject.act
  let U := a.pair.torsorObject.E
  let ε : U ⟶ 𝔸 (ULift (Fin a.pair.dimension)) := a.pair.openTorsor.eps
  have hε : IsOpenImmersion ε.left := a.pair.isOpen
  have tor : IsFppfGTorsor (G := (T).X) a.pair.torsorObject.π := a.pair.torsorObject.isTorsor
  obtain ⟨φ, n, hn, hφ⟩ := rankOneIsogeny_power b hb
  obtain ⟨labels, coords, hcoord, hact⟩ := mkStandardStablePair_rankOne_coordinates v d s hc
  obtain ⟨F, hF, hFt⟩ := exists_vector_power (s := s) hn
  have hG : Smooth (T).X.hom := splitTorus_smooth 1
  have hA : SmoothOfRelativeDimension a.pair.dimension
      (AffineSpace (ULift (Fin a.pair.dimension)) S ↘ S) :=
    AffineSpace.smoothOfRelativeDimension_fin _
  have hUs : Smooth U.hom := by
    rw [← Over.w ε]
    change Smooth (ε.left ≫ (AffineSpace (ULift (Fin a.pair.dimension)) S ↘ S))
    infer_instance
  have hUsep : IsSeparated U.hom := by
    rw [← Over.w ε]
    change IsSeparated (ε.left ≫ (AffineSpace (ULift (Fin a.pair.dimension)) S ↘ S))
    infer_instance
  have hUr : AlgebraicGeometry.IsReduced U.left := isReduced_of_smooth U.hom
  have hGU : Smooth ((T).X ⊗ U).hom := by rw [Over.tensorObj_hom]; infer_instance
  have hGUr : AlgebraicGeometry.IsReduced ((T).X ⊗ U).left := isReduced_of_smooth ((T).X ⊗ U).hom
  obtain ⟨i₀, hi₀⟩ := positivePowerSection ε ε id (fun _ => n)
    (fun u => coords.symm (F (coords u))) (by
      intro u k
      obtain ⟨⟨⟨i⟩, ⟨j⟩⟩, rfl⟩ := labels.symm.surjective k
      obtain rfl := Fin.eq_zero i
      have h := hcoord (coords.symm (F (coords u))) j
      rw [Homeomorph.apply_symm_apply, hF, hcoord u j] at h
      exact h.symm)
  have hc₀ : ∀ u : ComplexPoint U, coords (u ≫ i₀) = F (coords u) := by
    intro u
    rw [hi₀, Homeomorph.apply_symm_apply]
  have heq₀ : γ[(T).X, U] ≫ i₀ = ((b ≫ φ.hom).hom.hom ⊗ₘ i₀) ≫ γ[(T).X, U] := by
    refine equivariant_of_complex_points (b ≫ φ.hom) i₀ fun g u => ?_
    apply coords.injective
    have h1 := hc₀ (lift g u ≫ γ[(T).X, U])
    rw [Category.assoc] at h1
    refine h1.trans ?_
    refine (congrArg F (hact g u)).trans ?_
    refine Eq.trans ?_ (hact (g ≫ (b ≫ φ.hom).hom.hom) (u ≫ i₀)).symm
    rw [hFt, hc₀]
    exact congrArg (fun t : ℂˣ => t • F (coords u)) (hφ (ClosedPointAction.baseIso.hom ≫ g)).symm
  obtain ⟨hfin, hsurj⟩ := puncturedAffine_power_finite hn ε
    (mem_range_iff_coordinate_ne_zero ε labels coords.toEquiv hcoord) i₀ (by
      intro u k
      obtain ⟨⟨⟨i⟩, ⟨j⟩⟩, rfl⟩ := labels.symm.surjective k
      obtain rfl := Fin.eq_zero i
      have h := hcoord (u ≫ i₀) j
      rw [hc₀, hF, hcoord u j] at h
      exact h.symm)
  exact ⟨φ, i₀, heq₀, hfin, hsurj⟩

/-- For an isogeny `b` of the one-dimensional torus, the standard stable pair of positive level
maps, equivariantly along `b` and by a finite surjective map of total spaces, to another stable
pair of the same level and dimension: raise all coordinates to the absolute value of the degree of `b`. -/
theorem exists_rankOnePowerPair (b : T ⟶ T) (hb : TauCeti.GroupScheme.IsIsogeny b) (s : ℕ)
    (v d v' d' : ℤ) (hc : d - v < ((s + 1 : ℕ) : ℤ)) (hc' : d' - v' < ((s + 1 : ℕ) : ℤ)) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    letI := a.pair.torsorObject.act
    ∃ (c : EdidinGrahamStablePair (K := ℂ) 1 v' d')
      (i : a.pair.torsorObject.E ⟶ c.pair.torsorObject.E)
      (g : a.pair.quotient ⟶ c.pair.quotient),
      letI := c.pair.torsorObject.act
      c.codim = s + 1 ∧ c.pair.dimension = a.pair.dimension ∧
      γ[(T).X, a.pair.torsorObject.E] ≫ i =
        (b.hom.hom ⊗ₘ i) ≫ γ[(T).X, c.pair.torsorObject.E] ∧
      i ≫ c.pair.torsorObject.π = a.pair.torsorObject.π ≫ g ∧
      IsFinite i.left ∧ Surjective i.left := by
  intro a
  letI act := a.pair.torsorObject.act
  let U := a.pair.torsorObject.E
  have tor : IsFppfGTorsor (G := (T).X) a.pair.torsorObject.π := a.pair.torsorObject.isTorsor
  obtain ⟨φ, i₀, heq₀, hfin, hsurj⟩ := exists_rankOnePowerSelf b hb s v d hc
  obtain ⟨c, l, q, hcod, hdim, -, hl⟩ := exists_twistedStablePair φ (v' := v') (d' := d') a hc'
  letI actc := c.pair.torsorObject.act
  have torc : IsFppfGTorsor (G := (T).X) c.pair.torsorObject.π := c.pair.torsorObject.isTorsor
  let i : U ⟶ c.pair.torsorObject.E := i₀ ≫ l.inv
  have hi : γ[(T).X, U] ≫ i = (b.hom.hom ⊗ₘ i) ≫ γ[(T).X, c.pair.torsorObject.E] := by
    apply (cancel_mono l.hom).mp
    have hil : i ≫ l.hom = i₀ := by rw [Category.assoc, l.inv_hom_id, Category.comp_id]
    rw [Category.assoc, hil, heq₀, Category.assoc, hl, ← Category.assoc, tensorHom_comp_tensorHom,
      hil]
    rfl
  obtain ⟨g, hg, -⟩ := torsor_map_of_equivariant (πU := a.pair.torsorObject.π)
    (πV := c.pair.torsorObject.π) (p := b.hom.hom) (i := i) hi.symm
  have hli : IsIso l.inv.left := inferInstanceAs (IsIso ((Over.forget S).map l.inv))
  have hil : i.left = i₀.left ≫ l.inv.left := rfl
  refine ⟨c, i, g, hcod, hdim, hi, hg, ?_, ?_⟩
  · rw [hil]; infer_instance
  · rw [hil]; infer_instance

end HodgeAtoms.Stack
