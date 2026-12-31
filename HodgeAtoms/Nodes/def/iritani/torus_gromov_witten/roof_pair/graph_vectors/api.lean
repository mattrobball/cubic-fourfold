module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology

public noncomputable section

namespace HodgeAtoms

local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

/-- The coordinatewise power graph on the punctured vector spaces is equivariant
for its cocharacter. Projection to each block of exponent one recovers the input. -/
theorem torusPowerGraph (s i j : ℕ) :
    let w := fun b : Bool => if b then i else j
    ∃ F : C(𝔼[s], TorusVectors Bool s),
      (∀ u b k, (F u b).val k = (u.val k) ^ w b) ∧
      (∀ b, w b = 1 → ∀ u, F u b = u) ∧
      (∀ (t : ℂˣ) u, F (t • u) = loopCocharacter i j t • F u) := by
  intro w
  let P : 𝔼[s] → TorusVectors Bool s := fun u b =>
    ⟨fun k => u.val k ^ w b, by
      change (fun k => u.val k ^ w b) ≠ 0
      intro h
      apply u.property
      funext k
      by_contra hk
      exact pow_ne_zero (w b) hk (congrFun h k)⟩
  have hP : Continuous P := by
    apply continuous_pi
    intro b
    apply Continuous.subtype_mk
    exact continuous_pi fun k => ((continuous_apply k).comp continuous_subtypeVal).pow _
  refine ⟨⟨P,hP⟩, fun _ _ _ => rfl, ?_, ?_⟩
  · intro b hb u
    apply Subtype.ext
    funext k
    change u.val k ^ w b = u.val k
    rw [hb, pow_one]
  · intro t u
    funext b
    have hw : loopCocharacter i j t b = t ^ w b := by
      cases b <;> simp [loopCocharacter, w]
    change P (t • u) b = loopCocharacter i j t b • P u b
    rw [hw]
    apply Subtype.ext
    funext k
    change ((t : ℂ) * u.val k) ^ w b = ((t ^ w b : ℂˣ) : ℂ) * u.val k ^ w b
    rw [mul_pow, Units.val_pow_eq_pow_val]

end HodgeAtoms
