module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.coordinate_units
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.toric_unit_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.source_chart_fields
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme.api
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Reductive.Over
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType

/-!
# A realization of a subdivision is a pullback along any smooth boundary coordinates

Let `f : W' ⟶ W` realize a subdivision `Δ` and let `p` be a closed point of `W` in the cell `c`.
Near `p`, the morphism `f` is the pullback of the toric morphism of `Δ` at `c` along every smooth
morphism to the affine space on the rays of `c` whose coordinate hyperplanes pull back to the
boundary components. So the local model of a realization does not depend on the chart.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- In a cartesian monoidal category, `π × T` is the pullback of `π` along the first projection. -/
theorem isPullback_whiskerRight_fst {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {X Y : C} (π : X ⟶ Y) (T : C) : IsPullback (π ▷ T) (fst X T) (fst Y T) π := by
  refine ⟨⟨whiskerRight_fst π T⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => lift s.snd (s.fst ≫ snd Y T)) (fun s => ?_) (fun s => ?_) (fun s m h₁ h₂ => ?_)⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, s.condition]
    · rw [Category.assoc, whiskerRight_snd, lift_snd]
  · exact lift_fst _ _
  · apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, h₂]
    · rw [lift_snd, ← h₁, Category.assoc, whiskerRight_snd]

/-- A pullback square over an open restricts to a pullback square over a smaller open. -/
theorem isPullback_morphismRestrict_homOfLE {X Y Z T : Scheme.{0}} {f : X ⟶ Y} {V V' : Y.Opens}
    (h : V' ≤ V) {q : (f ⁻¹ᵁ V).toScheme ⟶ Z} {b : V.toScheme ⟶ T} {π : Z ⟶ T}
    (hp : IsPullback (f ∣_ V) q b π) :
    IsPullback (f ∣_ V') (X.homOfLE (f.preimage_mono h) ≫ q) (Y.homOfLE h ≫ b) π := by
  have h1 : IsPullback (X.homOfLE (f.preimage_mono h) ≫ (f ⁻¹ᵁ V).ι) (f ∣_ V') f
      (Y.homOfLE h ≫ V.ι) := by
    rw [Scheme.homOfLE_ι, Scheme.homOfLE_ι]
    exact (isPullback_morphismRestrict f V').flip
  have h2 := h1.of_right (by
    rw [← cancel_mono V.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      Scheme.homOfLE_ι, Scheme.homOfLE_ι_assoc, morphismRestrict_ι])
    (isPullback_morphismRestrict f V).flip
  exact (h2.paste_horiz hp.flip).flip

/-- A morphism isomorphic over `V` to a pullback of `π × T` along `a` is a pullback of `π` along the
first component of `a`. -/
private lemma isPullback_of_iso_whiskerRight {X Y T : Over 𝐒} (π : X ⟶ Y) {V P : Scheme.{0}}
    (g : P ⟶ V) (a : V ⟶ (Y ⊗ T).left)
    (e : Over.mk g ≅ Over.mk (pullback.fst a (π ▷ T).left)) :
    IsPullback g (e.hom.left ≫ pullback.snd a (π ▷ T).left ≫ (fst X T).left)
      (a ≫ (fst Y T).left) π.left := by
  have h1 := isPullback_of_overMk_iso g a (π ▷ T).left e
  have h2 := (isPullback_whiskerRight_fst π T).map (Over.forget 𝐒)
  have h3 := h1.paste_vert h2
  simpa using h3

/-- The split torus is smooth over `Spec ℂ`. -/
private lemma smooth_splitTorusOver (m : ℕ) : Smooth (splitTorusOver 𝐒 (Fin m)).X.hom := by
  have hsplit : TauCeti.GroupScheme.IsSplitTorus (splitTorusOver 𝐒 (Fin m)) := by
    rw [splitTorusOver_def]
    haveI : AddGroup.FG (Fin m →₀ ℤ) := AddGroup.fg_iff_mul_fg.mpr inferInstance
    exact TauCeti.GroupScheme.isSplitTorus_diagonalizable (S := 𝐒) (Fin m →₀ ℤ)
  exact hsplit.smooth

/-- The affine component of an étale morphism to the product of an affine space and a split torus is
smooth. -/
theorem smooth_comp_fst_of_etale {n : Type} {m : ℕ} {V : Scheme.{0}}
    (a : V ⟶ (𝔸(n; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X).left) [Etale a] :
    Smooth (a ≫ (fst (𝔸(n; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left) := by
  have := smooth_splitTorusOver m
  have h3 : Smooth (fst (𝔸(n; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left := by
    rw [Over.fst_left]
    infer_instance
  exact MorphismProperty.comp_mem @Smooth _ _ inferInstance h3

/-- Let `f` realize `Δ` and let `p` be a closed point in the cell `c`. If `b : V ⟶ 𝔸^{rays c}` is a
smooth morphism over `Spec ℂ` from an open neighbourhood of `p` whose coordinate hyperplanes pull
back to the boundary components, then near `p` the morphism `f` is the pullback along `b` of the
toric morphism of `Δ` at `c`. -/
theorem RealizesSubdivision.exists_isPullback {W W' : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral W'.left] [IsSeparated W'.hom] [LocallyOfFiniteType W'.hom] [QuasiCompact W'.hom]
    {U : W.left.Opens} {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : W' ⟶ W} (hf : RealizesSubdivision W W' U hK Δ f)
    {p : W.left} (hp : IsClosed ({p} : Set W.left))
    {c : (toroidalBoundaryComplex W.left (U : Set W.left)).Cell}
    (hc : p ∈ toroidalBoundaryComplex.carrier c) [Fintype ((ConeComplex.mk _ hK).rays c)]
    {V : W.left.Opens} (hpV : p ∈ V)
    (b : V.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c; 𝐒)) [Smooth b]
    (hb : b ≫ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒) ↘ 𝐒) = V.ι ≫ W.hom)
    (hcoord : ∀ (r : (ConeComplex.mk _ hK).rays c) (x : V.toScheme),
      b x ∈ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
        V.ι x ∈ toroidalBoundaryComplex.component r.1) :
    ∃ (V' : W.left.Opens) (h : V' ≤ V), p ∈ V' ∧
      ∃ q : (f.left ⁻¹ᵁ V').toScheme ⟶ (Δ.fan c).algebraicRealization,
        IsPullback (f.left ∣_ V') q (W.left.homOfLE h ≫ b) (Δ.toricMap c).left := by
  classical
  have := hK.finite_ray
  obtain rfl : ‹Fintype ((ConeComplex.mk _ hK).rays c)› = Fintype.ofFinite _ :=
    Subsingleton.elim _ _
  let : Fintype ((ConeComplex.mk _ hK).rays c) := Fintype.ofFinite _
  obtain ⟨η, m, -, e, -, hη, ⟨iso⟩⟩ := hf.exists_chart p hp c hc
  let a₀ : η.chart.V.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c; 𝐒) :=
    (η.chart.eta ≫ e.hom.left) ≫ (fst _ (splitTorusOver 𝐒 (Fin m)).X).left
  have h₀ := isPullback_of_iso_whiskerRight (Δ.toricMap c) (f.left ∣_ η.chart.V)
    (η.chart.eta ≫ e.hom.left) iso
  have ha₀ : a₀ ≫ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒) ↘ 𝐒) = η.chart.V.ι ≫ W.hom := by
    have h1 := Over.w (e.hom ≫ fst _ (splitTorusOver 𝐒 (Fin m)).X)
    rw [← η.chart.eta_over_base, ← h1]
    simp only [a₀, Category.assoc, Over.comp_left]
    rfl
  have hs₀ : Smooth a₀ := by
    have := η.chart.eta_etale
    have : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
    exact smooth_comp_fst_of_etale (η.chart.eta ≫ e.hom.left)
  obtain ⟨V', hV', hpV', hle⟩ := exists_isAffineOpen_mem_and_subset
    (show p ∈ V ⊓ η.chart.V from ⟨hpV, η.chart.p_mem_V⟩)
  have h1 : V' ≤ V := le_trans hle inf_le_left
  have h2 : V' ≤ η.chart.V := le_trans hle inf_le_right
  have : IsAffine V'.toScheme := hV'
  have : Nonempty V'.toScheme := ⟨⟨p, hpV'⟩⟩
  obtain ⟨u, hu⟩ := exists_units_coord_of_zeroLocus (W.left.homOfLE h2 ≫ a₀) (W.left.homOfLE h1 ≫ b)
    (fun r x => by
      have e1 := hη r (W.left.homOfLE h2 x)
      have e2 := hcoord r (W.left.homOfLE h1 x)
      have e3 : η.chart.V.ι (W.left.homOfLE h2 x) = V.ι (W.left.homOfLE h1 x) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
      rw [e3] at e1
      exact e1.trans e2.symm)
  refine ⟨V', h1, hpV', (exists_isPullback_toricMap_of_units Δ c ?_ u hu
    (isPullback_morphismRestrict_homOfLE h2 h₀)).imp fun _ h => h.1⟩
  rw [Category.assoc, Category.assoc, ha₀, hb, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc]

end HodgeAtoms
