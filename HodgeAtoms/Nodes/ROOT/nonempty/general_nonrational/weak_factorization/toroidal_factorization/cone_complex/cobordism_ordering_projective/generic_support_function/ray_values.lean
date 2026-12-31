module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone
public import TauCeti.Geometry.Toric.Algebraic.Fan.Ray
public import TauCeti.LinearAlgebra.Basis.SumExtend
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsPiDependent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_minimal_cell_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_pi_circuit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.circuit_center
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Ray values of a cobordism: the perturbation forms

For integer values `F` on the global cones of a simplicial projective cobordism `B` and a
cone `γ` of the fan over a cell `c`, `rayForm F γ` is the rational linear form taking the
value `F` of the global ray on the primitive generator of each ray of `γ`. The forms for
different cones agree on intersections, the resulting function `rayChi F` on each support
is compatible under restriction to faces, and `rayForm` is rational on the lattice. These
are the perturbation data for a generic strictly convex support function (Abramovich,
Matsuki, Rashid, Proposition 4.4): adding a large multiple of a projective support
function to `rayChi` separates the slopes of circuits that occur over a common cell.
-/

public section

namespace HodgeAtoms

universe u

open TauCeti.Toric

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {B : K.Cobordism}

/-- The cast of a rational cell vector to a real cell vector, rationally linear. -/
private def ratCastReal (c : K.Cell) : ((K.rays c → ℚ) × ℚ) →ₗ[ℚ] ((K.rays c → ℝ) × ℝ) where
  toFun w := (fun r => (w.1 r : ℝ), (w.2 : ℝ))
  map_add' x y := by
    ext r <;> simp [Pi.add_apply]
  map_smul' q w := by
    ext r <;> simp [Algebra.smul_def]

/-- The primitive generator of a ray of a cone of the fan over `c`, as a vector. -/
noncomputable def rayGen {c : K.Cell} {γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (hγ : γ ∈ (B.fan c).cones) (τ : ToricRay γ) : (K.rays c → ℝ) × ℝ :=
  K.heightLattice c
    ((Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ).primitiveGenerator)

/-- The global cone represented by a fan ray over a cell. -/
def fanRayGlob {c : K.Cell} (ρ : (B.fan c).Ray) : B.GlobalCone :=
  (⟨c, ρ.toCone.val, ρ.toCone.property⟩ : B.CellCone).toGlobal

/-- The primitive generator of a ray of a cone of the fan over `c`, as a rational vector. -/
private noncomputable def rayGenQ {c : K.Cell} {γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (hγ : γ ∈ (B.fan c).cones) (τ : ToricRay γ) : (K.rays c → ℚ) × ℚ :=
  (((Int.castAddHom ℚ).compLeft (K.rays c)).prodMap (Int.castAddHom ℚ))
    ((Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ).primitiveGenerator)

/-- The cast of a rational primitive generator to reals is the real primitive generator. -/
private lemma ratCastReal_rayGenQ {c : K.Cell} {γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (hγ : γ ∈ (B.fan c).cones) (τ : ToricRay γ) :
    ratCastReal c (rayGenQ hγ τ) = rayGen hγ τ := by
  apply Prod.ext
  · funext r
    simp [ratCastReal, rayGenQ, rayGen, ConeComplex.heightLattice, ConeComplex.cellLattice]
  · simp [ratCastReal, rayGenQ, rayGen, ConeComplex.heightLattice, ConeComplex.cellLattice]

/-- The rational primitive generators of the rays of a simplicial cone are linearly
independent over `ℚ`. -/
private lemma linearIndependent_rayGenQ {c : K.Cell}
    {γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (hγ : γ ∈ (B.fan c).cones) :
    LinearIndependent ℚ (rayGenQ hγ) := by
  classical
  haveI : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  haveI : Finite (K.rays c) := Finite.of_injective _ Subtype.val_injective
  letI : Fintype (K.rays c) := Fintype.ofFinite _
  haveI : Finite (B.fan c).cones := (B.fan c).finite_cones.to_subtype
  haveI : Finite (B.fan c).Ray := Finite.of_injective _ Subtype.val_injective
  haveI : Finite (ToricRay γ) := Finite.of_equiv _ ((B.fan c).rayEquiv ⟨γ, hγ⟩)
  have hsal : (γ : ConvexCone ℝ ((K.rays c → ℝ) × ℝ)).Salient :=
    ((B.fan c).isToricCone hγ).salient
  have hgenR : ∀ τ : ToricRay γ, rayGen hγ τ ∈ τ.toPointedCone ∧ rayGen hγ τ ≠ 0 := by
    intro τ
    constructor
    · have hm := (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ).primitiveGenerator_mem
      simpa [rayGen] using hm
    · intro h0
      simp only [rayGen] at h0
      exact (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ).primitiveGenerator_isPrimitive.ne_zero
        ((B.fan c).lattice.injective (h0.trans (map_zero _).symm))
  have hliR : LinearIndependent ℝ (rayGen hγ) :=
    linearIndependent_rayGen_of_isSimplicial (B.isSimplicial c γ hγ) hsal hgenR
  have hinj : Function.Injective (fun r : ℚ => r • (1 : ℝ)) := by
    intro a b hab
    simpa using hab
  have h1 : LinearIndependent ℚ (fun τ => rayGen hγ τ) :=
    hliR.restrict_scalars hinj
  have h2 : LinearIndependent ℚ ((ratCastReal c) ∘ rayGenQ hγ) := by
    have hcomp : (ratCastReal c) ∘ rayGenQ hγ = rayGen hγ :=
      funext (ratCastReal_rayGenQ hγ)
    rwa [hcomp]
  exact LinearIndependent.of_comp (ratCastReal c) h2
/-- The rational perturbation form of a cone for values `F`: the rational linear form
taking the value `F` of the global ray on the rational primitive generator of each ray
of the cone and `0` on the complementary summand of the extended basis
`Module.Basis.sumExtend` of the rational primitive generators. -/
private noncomputable def rayFormQ (F : B.GlobalCone → ℤ) (c : K.Cell)
    (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hγ : γ ∈ (B.fan c).cones) :
    ((K.rays c → ℚ) × ℚ) →ₗ[ℚ] ℚ :=
  (Module.Basis.sumExtend (linearIndependent_rayGenQ hγ)).constr ℚ
    (Sum.elim (fun τ => (F (fanRayGlob (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ)) : ℚ))
      (fun _ => 0))

/-- The rational perturbation form takes the prescribed value on each rational
primitive generator. -/
private lemma rayFormQ_rayGenQ (F : B.GlobalCone → ℤ) (c : K.Cell)
    (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hγ : γ ∈ (B.fan c).cones)
    (τ : ToricRay γ) :
    rayFormQ F c γ hγ (rayGenQ hγ τ) =
      (F (fanRayGlob (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ)) : ℚ) := by
  show (Module.Basis.sumExtend (linearIndependent_rayGenQ hγ)).constr ℚ _
    (rayGenQ hγ τ) = _
  rw [← Module.Basis.sumExtend_apply_inl (linearIndependent_rayGenQ hγ) τ,
    Module.Basis.constr_basis]
  rfl

/-- A rational cell vector is the combination of the standard rational vectors with
its own coordinates. -/
private lemma rat_decomp {c : K.Cell} [Fintype (K.rays c)] [DecidableEq (K.rays c)]
    (w : (K.rays c → ℚ) × ℚ) :
    w = (∑ r, w.1 r • ((Pi.single r 1, 0) : (K.rays c → ℚ) × ℚ)) + w.2 • (0, 1) := by
  apply Prod.ext
  · funext s
    have h1 : (∑ r, w.1 r • ((Pi.single r 1, 0) : (K.rays c → ℚ) × ℚ)).1 =
        ∑ r, w.1 r • Pi.single r 1 := by
      have h := map_sum (LinearMap.fst ℚ (K.rays c → ℚ) ℚ)
        (fun r => w.1 r • ((Pi.single r 1, 0) : (K.rays c → ℚ) × ℚ)) Finset.univ
      simp only [LinearMap.fst_apply, Prod.smul_fst] at h
      exact h
    rw [Prod.fst_add, Prod.smul_fst, h1]
    simp [Finset.sum_apply, Pi.single_apply]
  · have hsum : (∑ r, w.1 r • ((Pi.single r 1, 0) : (K.rays c → ℚ) × ℚ)).2 = 0 := by
      have h := map_sum (LinearMap.snd ℚ (K.rays c → ℚ) ℚ)
        (fun r => w.1 r • ((Pi.single r 1, 0) : (K.rays c → ℚ) × ℚ)) Finset.univ
      simp only [LinearMap.snd_apply, Prod.smul_snd] at h
      simpa using h
    rw [Prod.snd_add, Prod.smul_snd, hsum]
    simp

/-- The perturbation form of a cone for values `F` on global cones: the real linear
form obtained from the rational perturbation form `rayFormQ` by reading its values on
the standard rational basis vectors in `ℝ` and extending by the standard real
coordinates. This is an explicit formula, not a choice from an existence statement:
on the span of the ray generators it is the unique form taking the prescribed values
there (`rayForm_eqOn_span`), and at a rational point it is the cast of the rational
form's value (`rayForm_ratCastReal_apply`). -/
noncomputable def rayForm (F : B.GlobalCone → ℤ) (c : K.Cell)
    (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hγ : γ ∈ (B.fan c).cones) :
    ((K.rays c → ℝ) × ℝ) →ₗ[ℝ] ℝ := by
  classical
  haveI : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  haveI : Finite (K.rays c) := Finite.of_injective _ Subtype.val_injective
  letI : Fintype (K.rays c) := Fintype.ofFinite _
  exact (∑ r, ((rayFormQ F c γ hγ (Pi.single r 1, 0) : ℚ) : ℝ) •
      ((LinearMap.proj r).comp (LinearMap.fst ℝ (K.rays c → ℝ) ℝ))) +
    ((rayFormQ F c γ hγ (0, 1) : ℚ) : ℝ) • (LinearMap.snd ℝ (K.rays c → ℝ) ℝ)

/-- At a rational point, the perturbation form is the cast of the rational perturbation
form's value there. -/
private lemma rayForm_ratCastReal_apply (F : B.GlobalCone → ℤ) (c : K.Cell)
    (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hγ : γ ∈ (B.fan c).cones)
    (w : (K.rays c → ℚ) × ℚ) :
    rayForm F c γ hγ (ratCastReal c w) = ((rayFormQ F c γ hγ w : ℚ) : ℝ) := by
  classical
  haveI : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  haveI : Finite (K.rays c) := Finite.of_injective _ Subtype.val_injective
  letI : Fintype (K.rays c) := Fintype.ofFinite _
  have h2 : rayFormQ F c γ hγ w =
      (∑ r, w.1 r * rayFormQ F c γ hγ (Pi.single r 1, 0)) +
        w.2 * rayFormQ F c γ hγ (0, 1) := by
    conv_lhs => rw [rat_decomp w]
    rw [map_add, map_sum, map_smul, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by rw [map_smul, smul_eq_mul]
  have hdef : rayForm F c γ hγ =
      (∑ r, ((rayFormQ F c γ hγ (Pi.single r 1, 0) : ℚ) : ℝ) •
          ((LinearMap.proj r).comp (LinearMap.fst ℝ (K.rays c → ℝ) ℝ))) +
        ((rayFormQ F c γ hγ (0, 1) : ℚ) : ℝ) •
          (LinearMap.snd ℝ (K.rays c → ℝ) ℝ) := rfl
  rw [hdef, h2]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    smul_eq_mul]
  show (∑ r, ((rayFormQ F c γ hγ (Pi.single r 1, 0) : ℚ) : ℝ) * (w.1 r : ℝ)) +
      ((rayFormQ F c γ hγ (0, 1) : ℚ) : ℝ) * (w.2 : ℝ) = _
  rw [Rat.cast_add, Rat.cast_sum]
  congr 1
  · exact Finset.sum_congr rfl fun r _ => by rw [Rat.cast_mul, mul_comm]
  · rw [Rat.cast_mul, mul_comm]

/-- The perturbation form takes the value `F` of the global ray on each ray generator. -/
theorem rayForm_gen (F : B.GlobalCone → ℤ) (c : K.Cell)
    (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hγ : γ ∈ (B.fan c).cones) (τ : ToricRay γ) :
    rayForm F c γ hγ (rayGen hγ τ) =
      (F (fanRayGlob (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ)) : ℝ) := by
  rw [← ratCastReal_rayGenQ hγ τ, rayForm_ratCastReal_apply, rayFormQ_rayGenQ]
  simp

/-- The perturbation form is rational on rational points. -/
private lemma rayForm_ratCastReal (F : B.GlobalCone → ℤ) (c : K.Cell)
    (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hγ : γ ∈ (B.fan c).cones)
    (w : (K.rays c → ℚ) × ℚ) :
    ∃ q : ℚ, rayForm F c γ hγ (ratCastReal c w) = (q : ℝ) :=
  ⟨rayFormQ F c γ hγ w, rayForm_ratCastReal_apply F c γ hγ w⟩

/-- A perturbation form for a cone: the explicit real linear form above takes the
prescribed value `F` (of a global ray) on the primitive generator of each ray of the
cone and rational values on rational points. -/
private lemma exists_rayForm (F : B.GlobalCone → ℤ) (c : K.Cell)
    (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hγ : γ ∈ (B.fan c).cones) :
    ∃ n : ((K.rays c → ℝ) × ℝ) →ₗ[ℝ] ℝ,
      (∀ τ : ToricRay γ, n (rayGen hγ τ) =
        (F (fanRayGlob (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ)) : ℝ)) ∧
      ∀ w : (K.rays c → ℚ) × ℚ, ∃ q : ℚ, n (ratCastReal c w) = (q : ℝ) :=
  ⟨rayForm F c γ hγ, fun τ => rayForm_gen F c γ hγ τ,
    fun w => rayForm_ratCastReal F c γ hγ w⟩

/-- On the span of the ray generators of a cone, the perturbation form is pinned by
its prescribed values: any real linear form taking the same values on the ray
generators agrees with it there. -/
theorem rayForm_eqOn_span (F : B.GlobalCone → ℤ) (c : K.Cell)
    (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hγ : γ ∈ (B.fan c).cones)
    {n : ((K.rays c → ℝ) × ℝ) →ₗ[ℝ] ℝ}
    (hn : ∀ τ : ToricRay γ, n (rayGen hγ τ) =
      (F (fanRayGlob (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ)) : ℝ))
    {v : (K.rays c → ℝ) × ℝ} (hv : v ∈ Submodule.span ℝ (Set.range (rayGen hγ))) :
    n v = rayForm F c γ hγ v := by
  have hle : Submodule.span ℝ (Set.range (rayGen hγ)) ≤
      LinearMap.eqLocus n (rayForm F c γ hγ) :=
    Submodule.span_le.2 fun x hx => by
      obtain ⟨τ, rfl⟩ := hx
      exact LinearMap.mem_eqLocus.2 (by rw [hn τ, rayForm_gen])
  exact LinearMap.mem_eqLocus.1 (hle hv)

open Classical in
/-- The perturbation function attached to `F` at a point of a support: the value of the
perturbation form of any cone containing the point (they agree on intersections). -/
noncomputable def rayChi (F : B.GlobalCone → ℤ) (c : K.Cell) (v : (K.rays c → ℝ) × ℝ) : ℝ :=
  if h : ∃ γ, γ ∈ (B.fan c).cones ∧ v ∈ γ then
    rayForm F c (Classical.choose h) (Classical.choose_spec h).1 v
  else 0

/-- A face of a simplicial salient cone is the face spanned by the rays lying in it. -/
private lemma face_eq_faceOfRays {V : Type*} [AddCommGroup V] [Module ℝ V]
    {σ : PointedCone ℝ V} [Finite (ToricRay σ)] (hsal : (σ : ConvexCone ℝ V).Salient)
    (hσ : σ.IsSimplicial) {F : PointedCone ℝ V} (hF : F.IsFaceOf σ) :
    F = faceOfRays σ {τ : ToricRay σ | τ.toPointedCone ≤ F} := by
  classical
  letI : Fintype (ToricRay σ) := Fintype.ofFinite _
  choose gen hgen using fun τ : ToricRay σ => exists_mem_toricRay_ne_zero τ
  apply le_antisymm
  · intro x hxF
    have hxσ : x ∈ σ := hF.le hxF
    have hxuniv : x ∈ faceOfRays σ Set.univ := by
      rw [faceOfRays_univ hσ hsal]
      exact hxσ
    obtain ⟨a, -, ha0, hax⟩ :=
      (mem_faceOfRays_iff_sum Set.univ x hsal hgen).1 hxuniv
    have hvan : ∀ j, j ∉ {τ : ToricRay σ | τ.toPointedCone ≤ F} → a j = 0 := by
      intro j₀ hj₀
      by_contra haj
      have hpos : 0 < a j₀ := lt_of_le_of_ne (ha0 j₀) (fun h => haj h.symm)
      have hrest : ∑ j ∈ Finset.univ.erase j₀, a j • gen j ∈ σ :=
        Submodule.sum_mem _ fun j _ =>
          σ.smul_mem (ha0 j) (j.val.isFaceOf.le (hgen j).1)
      have hsplit : a j₀ • gen j₀ +
          (∑ j ∈ Finset.univ.erase j₀, a j • gen j) = x := by
        rw [← hax]
        exact Finset.add_sum_erase Finset.univ (fun j => a j • gen j) (Finset.mem_univ j₀)
      have hgenF : gen j₀ ∈ F :=
        hF.mem_of_smul_add_mem (j₀.val.isFaceOf.le (hgen j₀).1) hrest hpos
          (by rw [hsplit]; exact hxF)
      exact hj₀ (j₀.toPointedCone_le_of_mem (salient_toricRay_toPointedCone hsal j₀)
        (hgen j₀).1 (hgen j₀).2 hgenF)
    exact (mem_faceOfRays_iff_sum _ x hsal hgen).2 ⟨a, hvan, ha0, hax⟩
  · rw [faceOfRays_eq_hull_image hsal hgen]
    refine pointedHull_le_of_subset ?_
    rintro x ⟨τ, hτS, rfl⟩
    exact hτS (hgen τ).1

/-- The perturbation forms of two cones of one fan over a cell agree on their
intersection. -/
private lemma rayForm_eqOn_inf (F : B.GlobalCone → ℤ) {c : K.Cell}
    {γ δ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (hγ : γ ∈ (B.fan c).cones)
    (hδ : δ ∈ (B.fan c).cones) {v : (K.rays c → ℝ) × ℝ} (hvγ : v ∈ γ) (hvδ : v ∈ δ) :
    rayForm F c γ hγ v = rayForm F c δ hδ v := by
  classical
  haveI : Finite K.Cell := (PreConeComplex.isRegular_iff.1 K.isRegular).1
  haveI : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  haveI : Finite (K.rays c) := Finite.of_injective _ Subtype.val_injective
  haveI : Finite (B.fan c).cones := (B.fan c).finite_cones.to_subtype
  haveI : Finite (B.fan c).Ray := Finite.of_injective _ Subtype.val_injective
  haveI : Finite (ToricRay γ) := Finite.of_equiv _ ((B.fan c).rayEquiv ⟨γ, hγ⟩)
  haveI : Finite (ToricRay δ) := Finite.of_equiv _ ((B.fan c).rayEquiv ⟨δ, hδ⟩)
  have hsalγ : (γ : ConvexCone ℝ ((K.rays c → ℝ) × ℝ)).Salient :=
    ((B.fan c).isToricCone hγ).salient
  have hgenγ : ∀ τ : ToricRay γ, rayGen hγ τ ∈ τ.toPointedCone ∧ rayGen hγ τ ≠ 0 := by
    intro τ
    constructor
    · have hm := (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ).primitiveGenerator_mem
      simpa [rayGen] using hm
    · intro h0
      simp only [rayGen] at h0
      exact (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ).primitiveGenerator_isPrimitive.ne_zero
        ((B.fan c).lattice.injective (h0.trans (map_zero _).symm))
  -- The intersection, as the face of `γ` spanned by its rays lying in `δ`.
  have hθ : γ ⊓ δ = faceOfRays γ {τ : ToricRay γ | τ.toPointedCone ≤ δ} := by
    have h1 := face_eq_faceOfRays hsalγ (B.isSimplicial c γ hγ)
      ((B.fan c).inf_isFaceOf_left hγ hδ)
    rw [h1]
    congr 1
    ext τ
    simp only [Set.mem_setOf_eq, le_inf_iff]
    exact ⟨fun h => h.2, fun h => ⟨τ.val.isFaceOf.le, h⟩⟩
  have hvθ : v ∈ γ ⊓ δ := ⟨hvγ, hvδ⟩
  have hagree : ∀ x ∈ rayGen hγ '' {τ : ToricRay γ | τ.toPointedCone ≤ δ},
      rayForm F c γ hγ x = rayForm F c δ hδ x := by
    rintro x ⟨τ, hτδ, rfl⟩
    have hρδ : (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ).toCone ≤ ⟨δ, hδ⟩ := by
      show (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ).toCone.val ≤ δ
      simpa using hτδ
    have hgenδ : rayGen hδ
        ((Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ).toToricRay (B.fan c) ⟨δ, hδ⟩ hρδ) =
        rayGen hγ τ := by
      simp [rayGen, Fan.Ray.ofToricRay_toToricRay]
    nth_rewrite 2 [← hgenδ]
    rw [rayForm_gen, rayForm_gen]
    simp
  have hle : Submodule.span ℝ (rayGen hγ '' {τ : ToricRay γ | τ.toPointedCone ≤ δ}) ≤
      LinearMap.eqLocus (rayForm F c γ hγ) (rayForm F c δ hδ) :=
    Submodule.span_le.2 fun x hx =>
      LinearMap.mem_eqLocus.2 (hagree x hx)
  have hvspan : v ∈ Submodule.span ℝ
      (rayGen hγ '' {τ : ToricRay γ | τ.toPointedCone ≤ δ}) := by
    have h2 : v ∈ PointedCone.hull ℝ
        (rayGen hγ '' {τ : ToricRay γ | τ.toPointedCone ≤ δ}) := by
      rw [← faceOfRays_eq_hull_image hsalγ hgenγ, ← hθ]
      exact hvθ
    exact PointedCone.hull_le_span ℝ _ h2
  exact LinearMap.mem_eqLocus.1 (hle hvspan)

/-- At a point of a cone `γ`, the perturbation function is the perturbation form of `γ`. -/
theorem rayChi_of_mem (F : B.GlobalCone → ℤ) {c : K.Cell}
    {γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (hγ : γ ∈ (B.fan c).cones)
    {v : (K.rays c → ℝ) × ℝ} (hv : v ∈ γ) :
    rayChi F c v = rayForm F c γ hγ v := by
  have hex : ∃ γ, γ ∈ (B.fan c).cones ∧ v ∈ γ := ⟨γ, hγ, hv⟩
  unfold rayChi
  rw [dif_pos hex]
  exact rayForm_eqOn_inf F (Classical.choose_spec hex).1 hγ
    (Classical.choose_spec hex).2 hv

/-- Extension by zero of integer cell vectors from a face, as an integer linear map. -/
private noncomputable def extendIntLin {c d : K.Cell} (h : K.rays d ⊆ K.rays c) :
    ((K.rays d → ℤ) × ℤ) →ₗ[ℤ] ((K.rays c → ℤ) × ℤ) :=
  (K.faceExtendInt h).prodMap (LinearMap.id : ℤ →ₗ[ℤ] ℤ)

/-- Extension by zero after restriction to a face is the identity on vectors supported
on that face. -/
private lemma extendIntLin_restrictInt {c d : K.Cell} (h : K.rays d ⊆ K.rays c)
    (w : (K.rays c → ℤ) × ℤ) (hw : ∀ r : K.rays c, r.1 ∉ K.rays d → w.1 r = 0) :
    extendIntLin h (((LinearMap.funLeft ℤ ℤ (Set.inclusion h)).prodMap LinearMap.id) w) =
      w := by
  apply Prod.ext
  · funext r
    change ConeComplex.faceExtendInt h
      (((LinearMap.funLeft ℤ ℤ (Set.inclusion h)).prodMap LinearMap.id) w).1 r = w.1 r
    rw [ConeComplex.faceExtendInt_apply]
    by_cases hr : r.1 ∈ K.rays d
    · simp [hr]
    · simp [hr, hw r hr]
  · rfl

/-- A fan ray supported on a face restricts to a fan ray on the face, with the same
global cone and with primitive generator the restriction of the original one. -/
theorem fanRay_primitiveGenerator_restrict {c d : K.Cell} (h : K.rays d ⊆ K.rays c)
    (hf : K.faceLE d c) (ρ : (B.fan c).Ray)
    (hsupp : ∀ v ∈ ρ.toCone.val, ∀ r : K.rays c, r.1 ∉ K.rays d → v.1 r = 0) :
    ∃ ρ' : (B.fan d).Ray,
      ρ'.toCone.val = ρ.toCone.val.map
        ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) ∧
      ρ'.primitiveGenerator =
        ((LinearMap.funLeft ℤ ℤ (Set.inclusion h)).prodMap LinearMap.id)
          ρ.primitiveGenerator ∧
      fanRayGlob ρ' = fanRayGlob ρ := by
  classical
  set rTot := (LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ) with hrTot
  set ρ'cone := ρ.toCone.val.map rTot with hρ'cone
  have hmem : ρ'cone ∈ (B.fan d).cones := by
    rw [B.face_compat c d h hf]
    exact ⟨ρ.toCone.val, ⟨ρ.toCone.property, hsupp⟩, rfl⟩
  have hu_mem : K.heightLattice c ρ.primitiveGenerator ∈ ρ.toCone.val :=
    ρ.primitiveGenerator_mem
  have hu_ne : K.heightLattice c ρ.primitiveGenerator ≠ 0 := by
    intro h0
    exact ρ.primitiveGenerator_isPrimitive.ne_zero
      ((B.fan c).lattice.injective (h0.trans (map_zero _).symm))
  have hru_ne : rTot (K.heightLattice c ρ.primitiveGenerator) ≠ 0 := by
    intro hz
    apply hu_ne
    ext r
    · by_cases hr : r.1 ∈ K.rays d
      · have h2 := congrFun (congrArg Prod.fst hz) ⟨r.1, hr⟩
        simpa [hrTot] using h2
      · exact hsupp _ hu_mem r hr
    · have h2 := congrArg Prod.snd hz
      simpa [hrTot] using h2
  have hspan : Submodule.span ℝ (ρ'cone : Set ((K.rays d → ℝ) × ℝ)) =
      ℝ ∙ rTot (K.heightLattice c ρ.primitiveGenerator) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro v hv
      obtain ⟨w, hw, rfl⟩ := hv
      rw [Fan.Ray.toCone_eq_hull_primitiveGenerator ρ] at hw
      obtain ⟨a, -, rfl⟩ := PointedCone.mem_hull_singleton.1 hw
      have h2 : (a : ℝ) • rTot (K.heightLattice c ρ.primitiveGenerator) ∈
          ℝ ∙ rTot (K.heightLattice c ρ.primitiveGenerator) :=
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      simpa [map_smul] using h2
    · refine Submodule.span_le.2 (Set.singleton_subset_iff.mpr ?_)
      exact Submodule.subset_span ⟨_, hu_mem, rfl⟩
  have hfin : Module.finrank ℝ
      (Submodule.span ℝ (ρ'cone : Set ((K.rays d → ℝ) × ℝ))) = 1 := by
    rw [hspan]
    exact finrank_span_singleton hru_ne
  refine ⟨⟨⟨ρ'cone, hmem⟩, hfin⟩, rfl, ?_, ?_⟩
  · have hcompat : ∀ w : (K.rays c → ℤ) × ℤ,
        K.heightLattice d
          (((LinearMap.funLeft ℤ ℤ (Set.inclusion h)).prodMap LinearMap.id) w) =
          rTot (K.heightLattice c w) := by
      intro w
      apply Prod.ext
      · funext r
        simp [hrTot, ConeComplex.heightLattice, ConeComplex.cellLattice]
      · simp [hrTot, ConeComplex.heightLattice, ConeComplex.cellLattice]
    rw [Fan.Ray.primitiveGenerator_eq_iff]
    refine ⟨?_, ?_⟩
    · rw [hcompat]
      exact ⟨_, hu_mem, rfl⟩
    · obtain ⟨f, hf⟩ := TauCeti.isPrimitive_def.1 ρ.primitiveGenerator_isPrimitive
      have hw0 : ∀ r : K.rays c, r.1 ∉ K.rays d → ρ.primitiveGenerator.1 r = 0 := by
        intro r hr
        have h0 := hsupp _ hu_mem r hr
        change ((ρ.primitiveGenerator.1 r : ℝ)) = 0 at h0
        exact_mod_cast h0
      exact TauCeti.isPrimitive_def.2 ⟨f.comp (extendIntLin h), by
        simp only [LinearMap.comp_apply]
        rw [extendIntLin_restrictInt h _ hw0]
        exact hf⟩
  · have hisFace : (⟨c, ρ.toCone.val, ρ.toCone.property⟩ : B.CellCone).IsFaceRestriction
        ⟨d, ρ'cone, hmem⟩ :=
      CellCone.isFaceRestriction_iff.2 ⟨hf, h, hsupp, rfl⟩
    exact CellCone.toGlobal_eq_toGlobal_iff.2
      (Relation.EqvGen.rel _ _ hisFace).symm

/-- Over a fixed cell, distinct fan rays represent distinct global cones. -/
theorem fanRayGlob_injective {c : K.Cell} {ρ ρ' : (B.fan c).Ray}
    (hglob : fanRayGlob ρ = fanRayGlob ρ') : ρ = ρ' := by
  classical
  set x : B.CellCone := ⟨c, ρ.toCone.val, ρ.toCone.property⟩ with hx
  set x' : B.CellCone := ⟨c, ρ'.toCone.val, ρ'.toCone.property⟩ with hx'
  have hglob' : x.toGlobal = x'.toGlobal := hglob
  set m := x.toGlobal.minimalCellCone with hm
  have key : ∀ z : B.CellCone, z.toGlobal = x.toGlobal → z.IsFaceRestriction m := by
    intro z hz
    obtain ⟨y, ⟨hzy, hyfull⟩, -⟩ := CellCone.existsUnique_isFaceRestriction_isFullySupported z
    have hym : y = m := by
      apply GlobalCone.eq_minimalCellCone _ hyfull
      have h1 : z.toGlobal = y.toGlobal :=
        CellCone.toGlobal_eq_toGlobal_iff.2 (Relation.EqvGen.rel _ _ hzy)
      exact h1.symm.trans hz
    rwa [hym] at hzy
  have hxm : x.IsFaceRestriction m := key x rfl
  have hx'm : x'.IsFaceRestriction m := key x' hglob'.symm
  obtain ⟨hf, hsub, hvan, heq⟩ := CellCone.isFaceRestriction_iff.1 hxm
  obtain ⟨hf', hsub', hvan', heq'⟩ := CellCone.isFaceRestriction_iff.1 hx'm
  obtain ⟨ρ'', hρ''cone, hρ''pg, -⟩ :=
    fanRay_primitiveGenerator_restrict hsub hf ρ hvan
  obtain ⟨ρ''', hρ'''cone, hρ'''pg, -⟩ :=
    fanRay_primitiveGenerator_restrict hsub' hf' ρ' hvan'
  have heq2 : m.cone = ρ.toCone.val.map
      ((LinearMap.funLeft ℝ ℝ (Set.inclusion hsub)).prodMap LinearMap.id) := heq
  have heq2' : m.cone = ρ'.toCone.val.map
      ((LinearMap.funLeft ℝ ℝ (Set.inclusion hsub')).prodMap LinearMap.id) := heq'
  have hcone : ρ''.toCone.val = m.cone := by
    rw [hρ''cone, ← heq2]
  have hcone' : ρ'''.toCone.val = m.cone := by
    rw [hρ'''cone, ← heq2']
  have hray : ρ'' = ρ''' :=
    Subtype.ext (Subtype.ext (hcone.trans hcone'.symm))
  have hrestrict : ((LinearMap.funLeft ℤ ℤ (Set.inclusion hsub)).prodMap
        LinearMap.id) ρ.primitiveGenerator =
      ((LinearMap.funLeft ℤ ℤ (Set.inclusion hsub')).prodMap
        LinearMap.id) ρ'.primitiveGenerator := by
    have hpg := congrArg Fan.Ray.primitiveGenerator hray
    rw [hρ''pg, hρ'''pg] at hpg
    exact hpg
  have hsuppρ : ∀ r : K.rays c, r.1 ∉ K.rays m.cell → ρ.primitiveGenerator.1 r = 0 := by
    intro r hr
    have h0 := hvan _ ρ.primitiveGenerator_mem r hr
    change ((ρ.primitiveGenerator.1 r : ℝ)) = 0 at h0
    exact_mod_cast h0
  have hsuppρ' : ∀ r : K.rays c, r.1 ∉ K.rays m.cell → ρ'.primitiveGenerator.1 r = 0 := by
    intro r hr
    have h0 := hvan' _ ρ'.primitiveGenerator_mem r hr
    change ((ρ'.primitiveGenerator.1 r : ℝ)) = 0 at h0
    exact_mod_cast h0
  have hprim : ρ.primitiveGenerator = ρ'.primitiveGenerator := by
    calc ρ.primitiveGenerator =
        extendIntLin hsub (((LinearMap.funLeft ℤ ℤ (Set.inclusion hsub)).prodMap
          LinearMap.id) ρ.primitiveGenerator) :=
        (extendIntLin_restrictInt hsub _ hsuppρ).symm
      _ = extendIntLin hsub' (((LinearMap.funLeft ℤ ℤ (Set.inclusion hsub')).prodMap
          LinearMap.id) ρ'.primitiveGenerator) := by
        rw [hrestrict]
      _ = ρ'.primitiveGenerator :=
        extendIntLin_restrictInt hsub' _ hsuppρ'
  apply Subtype.ext
  apply Subtype.ext
  show ρ.toCone.val = ρ'.toCone.val
  rw [Fan.Ray.toCone_eq_hull_primitiveGenerator ρ,
    Fan.Ray.toCone_eq_hull_primitiveGenerator ρ', hprim]

/-- A ray generator lies on its ray and is nonzero. -/
theorem rayGen_mem_ne_zero {c : K.Cell}
    {γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (hγ : γ ∈ (B.fan c).cones)
    (τ : ToricRay γ) :
    rayGen hγ τ ∈ τ.toPointedCone ∧ rayGen hγ τ ≠ 0 := by
  constructor
  · have hm := (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ).primitiveGenerator_mem
    simpa [rayGen] using hm
  · intro h0
    simp only [rayGen] at h0
    exact (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ).primitiveGenerator_isPrimitive.ne_zero
      ((B.fan c).lattice.injective (h0.trans (map_zero _).symm))

/-- The height lattice map commutes with restriction of integer vectors to a face. -/
private lemma heightLattice_restrictInt {c d : K.Cell} (h : K.rays d ⊆ K.rays c)
    (w : ((K.rays c → ℤ) × ℤ)) :
    K.heightLattice d (((LinearMap.funLeft ℤ ℤ (Set.inclusion h)).prodMap
        LinearMap.id) w) =
      ((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id)
        (K.heightLattice c w) := by
  apply Prod.ext
  · funext r
    simp [ConeComplex.heightLattice, ConeComplex.cellLattice]
  · simp [ConeComplex.heightLattice, ConeComplex.cellLattice]

/-- The vertical vector over a cell is a combination of the ray generators of a circuit
with every coefficient nonzero. -/
theorem circuit_coeffs {c : K.Cell} {τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    [Fintype (ToricRay τ)] (hτ : B.IsCircuit c τ) :
    ∃ a : ToricRay τ → ℝ, (∀ j, a j ≠ 0) ∧
      (∑ j, a j • rayGen ((isCircuit_iff.1 hτ).1.1) j) = (0, 1) := by
  classical
  have hτmem : τ ∈ (B.fan c).cones := (isCircuit_iff.1 hτ).1.1
  have hτdep : IsPiDependent τ := (isCircuit_iff.1 hτ).1.2
  have hsal : (τ : ConvexCone ℝ ((K.rays c → ℝ) × ℝ)).Salient :=
    ((B.fan c).isToricCone hτmem).salient
  have hgen : ∀ j, rayGen hτmem j ∈ j.toPointedCone ∧ rayGen hτmem j ≠ 0 :=
    fun j => rayGen_mem_ne_zero hτmem j
  have h01mem : ((0, 1) : (K.rays c → ℝ) × ℝ) ∈
      Submodule.span ℝ (Set.range (rayGen hτmem)) := by
    have h1 : ((0, 1) : (K.rays c → ℝ) × ℝ) ∈ Submodule.span ℝ (τ : Set _) :=
      isPiDependent_iff_mem_span.1 hτdep
    have h2 : Submodule.span ℝ (τ : Set _) =
        Submodule.span ℝ (Set.range (rayGen hτmem)) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        intro x hx
        rw [hull_range_rayGen_of_isSimplicial (B.isSimplicial c τ hτmem) hsal hgen] at hx
        exact PointedCone.hull_le_span ℝ _ hx
      · rw [Submodule.span_le]
        rintro x ⟨j, rfl⟩
        exact Submodule.subset_span (j.val.isFaceOf.le (hgen j).1)
    rwa [h2] at h1
  obtain ⟨a, ha⟩ := exists_coeffs_of_mem_span_range (rayGen hτmem) h01mem
  refine ⟨a, ?_, ha⟩
  intro j₀
  by_contra haj
  set S₀ : Set (ToricRay τ) := {j | j ≠ j₀} with hS₀
  set θ := faceOfRays τ S₀ with hθ
  have hθface : θ.IsFaceOf τ :=
    faceOfRays_isFaceOf (B.isSimplicial c τ hτmem) hsal S₀
  have hθmem : θ ∈ (B.fan c).cones := (B.fan c).mem_of_isFaceOf hτmem hθface
  have hθdep : IsPiDependent θ := by
    rw [isPiDependent_iff_mem_span]
    have hθeq : θ = PointedCone.hull ℝ (rayGen hτmem '' S₀) :=
      faceOfRays_eq_hull_image hsal hgen S₀
    rw [hθeq]
    have hspan : Submodule.span ℝ
        ((PointedCone.hull ℝ (rayGen hτmem '' S₀) :
          PointedCone ℝ ((K.rays c → ℝ) × ℝ)) : Set ((K.rays c → ℝ) × ℝ)) =
        Submodule.span ℝ (rayGen hτmem '' S₀) := by
      apply le_antisymm
      · rw [Submodule.span_le]
        exact fun x hx => PointedCone.hull_le_span ℝ _ hx
      · rw [Submodule.span_le]
        exact fun x hx => Submodule.subset_span (PointedCone.subset_hull hx)
    rw [hspan, ← ha]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : j = j₀
    · subst hj
      rw [haj, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  have hmin : τ ≤ θ := (isCircuit_iff.1 hτ).2 ⟨hθmem, hθdep⟩ hθface.le
  have hgenτ : rayGen hτmem j₀ ∈ τ := j₀.val.isFaceOf.le (hgen j₀).1
  have hgenθ : rayGen hτmem j₀ ∉ θ := by
    show rayGen hτmem j₀ ∉ faceOfRays τ S₀
    exact (rayGen_mem_faceOfRays_iff (B.isSimplicial c τ hτmem) hsal S₀ j₀ hgen).not.2
      (fun h => h rfl)
  exact hgenθ (hmin hgenτ)

/-- A common denominator makes the perturbation form integral on the lattice. -/
theorem rayForm_integrality (F : B.GlobalCone → ℤ) (c : K.Cell)
    (γ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)) (hγ : γ ∈ (B.fan c).cones) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ n : (K.rays c → ℤ) × ℤ, ∃ k : ℤ,
      (D : ℝ) * rayForm F c γ hγ (K.heightLattice c n) = (k : ℝ) := by
  classical
  haveI : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  haveI : Finite (K.rays c) := Finite.of_injective _ Subtype.val_injective
  letI : Fintype (K.rays c) := Fintype.ofFinite _
  -- Values of the form on the standard rational basis vectors.
  choose val hval using fun i : (K.rays c) ⊕ Unit =>
    rayForm_ratCastReal F c γ hγ
      (Sum.elim (fun r => (Pi.single r 1, 0)) (fun _ => (0, 1)) i)
  obtain ⟨D, hD0, hD⟩ := exists_nat_mul_rat_mem_intCast val
  choose k hk using hD
  have hkR : ∀ i, (D : ℝ) * (val i : ℝ) = (k i : ℝ) := by
    intro i
    have h := congrArg (fun q : ℚ => (q : ℝ)) (hk i)
    push_cast at h
    exact h
  refine ⟨D, hD0, fun n => ?_⟩
  refine ⟨∑ i, (Sum.elim (fun r => n.1 r) (fun _ => n.2) i) * k i, ?_⟩
  -- The lattice point, as a rational combination of standard vectors.
  have hcast : K.heightLattice c n = ratCastReal c
      ((((Int.castAddHom ℚ).compLeft (K.rays c)).prodMap (Int.castAddHom ℚ)) n) := by
    apply Prod.ext
    · funext r
      simp [ratCastReal, ConeComplex.heightLattice, ConeComplex.cellLattice]
    · simp [ratCastReal, ConeComplex.heightLattice, ConeComplex.cellLattice]
  have hdecomp : ((((Int.castAddHom ℚ).compLeft (K.rays c)).prodMap
        (Int.castAddHom ℚ)) n) =
      (∑ r, ((n.1 r : ℤ) : ℚ) • ((Pi.single r 1, 0) : (K.rays c → ℚ) × ℚ)) +
        ((n.2 : ℤ) : ℚ) • (0, 1) := by
    apply Prod.ext
    · funext s
      have h1 : ((∑ r, ((n.1 r : ℤ) : ℚ) •
            ((Pi.single r 1, 0) : (K.rays c → ℚ) × ℚ))).1 =
          ∑ r, ((n.1 r : ℤ) : ℚ) • Pi.single r 1 := by
        have h := map_sum (LinearMap.fst ℚ (K.rays c → ℚ) ℚ)
          (fun r => ((n.1 r : ℤ) : ℚ) • ((Pi.single r 1, 0) : (K.rays c → ℚ) × ℚ))
          Finset.univ
        simp only [LinearMap.fst_apply, Prod.smul_fst] at h
        exact h
      rw [Prod.fst_add, Prod.smul_fst, h1]
      simp [Finset.sum_apply, Pi.single_apply]
    · have hsum : ((∑ r, ((n.1 r : ℤ) : ℚ) •
            ((Pi.single r 1, 0) : (K.rays c → ℚ) × ℚ))).2 = 0 := by
        have h := map_sum (LinearMap.snd ℚ (K.rays c → ℚ) ℚ)
          (fun r => ((n.1 r : ℤ) : ℚ) • ((Pi.single r 1, 0) : (K.rays c → ℚ) × ℚ))
          Finset.univ
        simp only [LinearMap.snd_apply, Prod.smul_snd] at h
        simpa using h
      rw [Prod.snd_add, Prod.smul_snd, hsum]
      simp
  have hform : rayForm F c γ hγ (K.heightLattice c n) =
      (∑ r, ((n.1 r : ℤ) : ℝ) * (val (Sum.inl r) : ℝ)) +
        ((n.2 : ℤ) : ℝ) * (val (Sum.inr ()) : ℝ) := by
    have step1 : ∀ (q : ℚ) (w : (K.rays c → ℚ) × ℚ),
        rayForm F c γ hγ (ratCastReal c (q • w)) =
          (q : ℝ) * rayForm F c γ hγ (ratCastReal c w) := by
      intro q w
      rw [map_smul, LinearMap.map_smul_of_tower]
      simp [Algebra.smul_def]
    have hvalr : ∀ r, rayForm F c γ hγ (ratCastReal c (Pi.single r 1, 0)) =
        (val (Sum.inl r) : ℝ) := fun r => hval (Sum.inl r)
    have hvalt : rayForm F c γ hγ (ratCastReal c (0, 1)) =
        (val (Sum.inr ()) : ℝ) := hval (Sum.inr ())
    rw [hcast, hdecomp, map_add, map_sum, map_add, map_sum]
    simp only [step1, hvalr, hvalt]
    push_cast
    ring
  rw [hform, mul_add, Finset.mul_sum]
  have hcastsum : ((∑ i, (Sum.elim (fun r => n.1 r) (fun _ => n.2) i) * k i : ℤ) : ℝ) =
      (∑ r, ((n.1 r : ℤ) : ℝ) * (k (Sum.inl r) : ℝ)) +
        ((n.2 : ℤ) : ℝ) * (k (Sum.inr ()) : ℝ) := by
    rw [Int.cast_sum, Fintype.sum_sum_type]
    simp [Int.cast_mul]
  rw [hcastsum]
  congr 1
  · exact Finset.sum_congr rfl fun r _ => by
      rw [show (D : ℝ) * (((n.1 r : ℤ) : ℝ) * (val (Sum.inl r) : ℝ)) =
        ((n.1 r : ℤ) : ℝ) * ((D : ℝ) * (val (Sum.inl r) : ℝ)) from by ring, hkR]
  · rw [show (D : ℝ) * (((n.2 : ℤ) : ℝ) * (val (Sum.inr ()) : ℝ)) =
      ((n.2 : ℤ) : ℝ) * ((D : ℝ) * (val (Sum.inr ()) : ℝ)) from by ring, hkR]

/-- The perturbation function is compatible with restriction to a face of a cell. -/
theorem rayChi_face (F : B.GlobalCone → ℤ) {c d : K.Cell} (h : K.rays d ⊆ K.rays c)
    (hf : K.faceLE d c) {v : (K.rays c → ℝ) × ℝ} (hv : v ∈ (B.fan c).support)
    (hvan : ∀ r : K.rays c, r.1 ∉ K.rays d → v.1 r = 0) :
    rayChi F c v = rayChi F d
      (((LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap LinearMap.id) v) := by
  classical
  haveI : Finite K.Cell := (PreConeComplex.isRegular_iff.1 K.isRegular).1
  haveI : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  obtain ⟨γ, hγ, hvγ⟩ := (B.fan c).mem_support.1 hv
  haveI : Finite (B.fan c).cones := (B.fan c).finite_cones.to_subtype
  haveI : Finite (B.fan c).Ray := Finite.of_injective _ Subtype.val_injective
  haveI : Finite (ToricRay γ) := Finite.of_equiv _ ((B.fan c).rayEquiv ⟨γ, hγ⟩)
  letI : Fintype (ToricRay γ) := Fintype.ofFinite _
  have hsal : (γ : ConvexCone ℝ ((K.rays c → ℝ) × ℝ)).Salient :=
    ((B.fan c).isToricCone hγ).salient
  have hgen : ∀ j, rayGen hγ j ∈ j.toPointedCone ∧ rayGen hγ j ≠ 0 :=
    fun j => rayGen_mem_ne_zero hγ j
  set S_d : Set (ToricRay γ) :=
    {τ | ∀ r : K.rays c, r.1 ∉ K.rays d → (rayGen hγ τ).1 r = 0} with hS_d
  set θ := faceOfRays γ S_d with hθ
  have hgennn : ∀ j r, 0 ≤ (rayGen hγ j).1 r := by
    intro j r
    have hmem : rayGen hγ j ∈ (B.fan c).support :=
      (B.fan c).subset_support hγ (j.val.isFaceOf.le (hgen j).1)
    have h1 : (rayGen hγ j).1 ∈ Prod.fst '' (B.fan c).support :=
      ⟨rayGen hγ j, hmem, rfl⟩
    rw [B.image_support c] at h1
    exact (PointedCone.mem_positive _ _).1 h1 r
  have hv_univ : v ∈ faceOfRays γ Set.univ := by
    rw [faceOfRays_univ (B.isSimplicial c γ hγ) hsal]
    exact hvγ
  obtain ⟨a, -, ha0, hav⟩ :=
    (mem_faceOfRays_iff_sum Set.univ v hsal hgen).1 hv_univ
  have haS : ∀ τ ∉ S_d, a τ = 0 := by
    intro τ hτ
    simp only [hS_d, Set.mem_setOf_eq, not_forall, not_imp] at hτ
    obtain ⟨r, hr, hne⟩ := hτ
    have hfst : v.1 = ∑ j, a j • (rayGen hγ j).1 := by
      have hmap := map_sum (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)
        (fun j => a j • rayGen hγ j) Finset.univ
      simp only [LinearMap.fst_apply, Prod.smul_fst] at hmap
      rw [← hmap, hav]
    have hsum0 : ∑ j, a j * (rayGen hγ j).1 r = 0 := by
      have h2 : v.1 r = ∑ j, a j * (rayGen hγ j).1 r := by
        rw [hfst]
        simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hvan r hr] at h2
      exact h2.symm
    have hle := Finset.single_le_sum (fun j _ => mul_nonneg (ha0 j) (hgennn j r))
      (Finset.mem_univ τ)
    rw [hsum0] at hle
    exact (mul_eq_zero.mp (le_antisymm hle (mul_nonneg (ha0 τ) (hgennn τ r)))).resolve_right hne
  have hvθ : v ∈ θ := (mem_faceOfRays_iff_sum S_d v hsal hgen).2 ⟨a, haS, ha0, hav⟩
  have hθface : θ.IsFaceOf γ := faceOfRays_isFaceOf (B.isSimplicial c γ hγ) hsal S_d
  have hθmem : θ ∈ (B.fan c).cones := (B.fan c).mem_of_isFaceOf hγ hθface
  have hθsupp : ∀ w ∈ θ, ∀ r : K.rays c, r.1 ∉ K.rays d → w.1 r = 0 := by
    intro w hw r hr
    change w ∈ faceOfRays γ S_d at hw
    rw [faceOfRays_eq_hull_image hsal hgen] at hw
    obtain ⟨b, hbS, hb0, hbw⟩ := (PointedCone.mem_hull_image_iff_sum).1 hw
    have hfst : w.1 = ∑ j, b j • (rayGen hγ j).1 := by
      have hmap := map_sum (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)
        (fun j => b j • rayGen hγ j) Finset.univ
      simp only [LinearMap.fst_apply, Prod.smul_fst] at hmap
      rw [← hmap, hbw]
    have hw1 : w.1 r = ∑ j, b j * (rayGen hγ j).1 r := by
      rw [hfst]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [hw1]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j ∈ S_d
    · have hjr : (rayGen hγ j).1 r = 0 := hj r hr
      rw [hjr, mul_zero]
    · rw [hbS j hj, zero_mul]
  set rTot := (LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ) with hrTot
  have hθ'mem : θ.map rTot ∈ (B.fan d).cones := by
    rw [B.face_compat c d h hf]
    exact ⟨θ, ⟨hθmem, hθsupp⟩, rfl⟩
  have hvθ' : rTot v ∈ θ.map rTot := ⟨v, hvθ, rfl⟩
  have hvsum : v = ∑ τ ∈ Finset.univ.filter (· ∈ S_d), a τ • rayGen hγ τ := by
    rw [← hav]
    exact (Finset.sum_subset (Finset.filter_subset _ _) (fun τ _ hτ => by
      rw [haS τ (fun hmem => hτ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem⟩)),
        zero_smul])).symm
  -- Restrict each supported ray to the face.
  have hchoose : ∀ τ : ToricRay γ, τ ∈ S_d → ∃ ρ' : (B.fan d).Ray,
      ρ'.toCone.val = (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ).toCone.val.map rTot ∧
      ρ'.primitiveGenerator =
        ((LinearMap.funLeft ℤ ℤ (Set.inclusion h)).prodMap LinearMap.id)
          (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ).primitiveGenerator ∧
      fanRayGlob ρ' = fanRayGlob (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ) := by
    intro τ hτ
    refine fanRay_primitiveGenerator_restrict h hf _ ?_
    intro w hw r hr
    rw [Fan.Ray.toCone_ofToricRay] at hw
    rw [toricRay_toPointedCone_eq_hull_rayGen hsal τ hgen] at hw
    obtain ⟨b, -, hb⟩ := PointedCone.mem_hull_singleton.1 hw
    rw [← hb]
    simp [Pi.smul_apply, smul_eq_mul, hτ r hr]
  choose ρ' hρ'cone hρ'pg hρ'glob using hchoose
  -- The value from the face side, cone by cone.
  have hsumθ : rayForm F c θ hθmem v =
      ∑ τ ∈ Finset.univ.filter (· ∈ S_d),
        a τ * (F (fanRayGlob (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ)) : ℝ) := by
    rw [hvsum, map_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    have hτS : τ ∈ S_d := (Finset.mem_filter.1 hτ).2
    have hρle : (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ).toCone ≤ ⟨θ, hθmem⟩ := by
      show (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ).toCone.val ≤ θ
      rw [Fan.Ray.toCone_ofToricRay]
      exact (toricRay_le_faceOfRays_iff (B.isSimplicial c γ hγ) hsal S_d τ).2 hτS
    have hgen_eq : rayGen hθmem
        ((Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ).toToricRay (B.fan c) ⟨θ, hθmem⟩ hρle) =
        rayGen hγ τ := by
      simp [rayGen, Fan.Ray.ofToricRay_toToricRay]
    rw [← hgen_eq, map_smul, rayForm_gen, smul_eq_mul]
    simp
  have hsumθ' : rayForm F d (θ.map rTot) hθ'mem (rTot v) =
      ∑ τ ∈ Finset.univ.filter (· ∈ S_d),
        a τ * (F (fanRayGlob (Fan.Ray.ofToricRay (B.fan c) ⟨γ, hγ⟩ τ)) : ℝ) := by
    rw [hvsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun τ hτ => ?_
    have hτS : τ ∈ S_d := (Finset.mem_filter.1 hτ).2
    have hle : (ρ' τ hτS).toCone ≤ ⟨θ.map rTot, hθ'mem⟩ := by
      show (ρ' τ hτS).toCone.val ≤ θ.map rTot
      rw [hρ'cone τ hτS, Fan.Ray.toCone_ofToricRay]
      exact Submodule.map_mono
        ((toricRay_le_faceOfRays_iff (B.isSimplicial c γ hγ) hsal S_d τ).2 hτS)
    have hgen_eq : rayGen hθ'mem
        ((ρ' τ hτS).toToricRay (B.fan d) ⟨θ.map rTot, hθ'mem⟩ hle) =
        rTot (rayGen hγ τ) := by
      simp only [rayGen, Fan.Ray.ofToricRay_toToricRay, hρ'pg τ hτS]
      rw [heightLattice_restrictInt]
    rw [map_smul, map_smul, ← hgen_eq, rayForm_gen, Fan.Ray.ofToricRay_toToricRay,
      hρ'glob τ hτS, smul_eq_mul]
  rw [rayChi_of_mem F hγ hvγ, rayChi_of_mem F hθ'mem hvθ',
    rayForm_eqOn_inf F hγ hθmem hvγ hvθ, hsumθ, hsumθ']

end ConeComplex.Cobordism

end HodgeAtoms
