module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Algebra.Field.Basic

@[expose] public section

namespace HodgeAtoms

/-- Fixing all but the first three arguments of a multilinear form over a field, precomposing those
three with a linear map and dividing by a constant gives a trilinear form. Division is totalized
in `K`, so `x / 0 = 0` for every `x : K`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.trilinear_append"]
theorem exists_trilinear_append
    {K : Type*} [Field K] {W W' : Type*} [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W'] {k : ℕ}
    (F : MultilinearMap (RingHom.id K) (fun _ : Fin (3 + k) => W') K)
    (l : W →ₗ[K] W') (w : Fin k → W') (q : K) :
    ∃ P : W →ₗ[K] W →ₗ[K] W →ₗ[K] K, ∀ a b c,
      P a b c = F (Fin.append ![l a, l b, l c] w) / q := by
  classical
  have hu (i : Fin 3) (u : Fin 3 → W') (x : W') :
      Fin.append (Function.update u i x) w =
        Function.update (Fin.append u w) (Fin.castAdd k i) x := by
    funext j
    refine Fin.addCases (fun t => ?_) (fun t => ?_) j
    · by_cases h : t = i
      · subst h; simp
      · have h' : Fin.castAdd k t ≠ Fin.castAdd k i := fun hc => h (Fin.castAdd_injective _ _ hc)
        simp [Function.update_of_ne, h, h']
    · have h' : Fin.natAdd 3 t ≠ Fin.castAdd k i := by
        intro hc
        have := congrArg Fin.val hc
        simp at this
        omega
      simp [Function.update_of_ne, h']
  have hadd (i : Fin 3) (u : Fin 3 → W') (x y : W') :
      F (Fin.append (Function.update u i (x + y)) w) =
        F (Fin.append (Function.update u i x) w) + F (Fin.append (Function.update u i y) w) := by
    simp only [hu, MultilinearMap.map_update_add]
  have hsmul (i : Fin 3) (u : Fin 3 → W') (r : K) (x : W') :
      F (Fin.append (Function.update u i (r • x)) w) =
        r * F (Fin.append (Function.update u i x) w) := by
    simp only [hu, MultilinearMap.map_update_smul, smul_eq_mul, RingHom.id_apply]
  have u0 (a b c x : W') : Function.update ![a, b, c] (0 : Fin 3) x = ![x, b, c] := by
    funext i; fin_cases i <;> rfl
  have u1 (a b c x : W') : Function.update ![a, b, c] (1 : Fin 3) x = ![a, x, c] := by
    funext i; fin_cases i <;> rfl
  have u2 (a b c x : W') : Function.update ![a, b, c] (2 : Fin 3) x = ![a, b, x] := by
    funext i; fin_cases i <;> rfl
  refine ⟨LinearMap.mk₂ K (fun a b =>
    { toFun := fun c => F (Fin.append ![l a, l b, l c] w) / q
      map_add' := fun c c' => by
        have := hadd 2 ![l a, l b, 0] (l c) (l c')
        simp only [u2] at this
        rw [map_add, this, add_div]
      map_smul' := fun r c => by
        have := hsmul 2 ![l a, l b, 0] r (l c)
        simp only [u2] at this
        rw [map_smul, this, RingHom.id_apply, smul_eq_mul, mul_div_assoc] })
    ?_ ?_ ?_ ?_, fun a b c => rfl⟩
  · intro a a' b
    ext c
    have := hadd 0 ![0, l b, l c] (l a) (l a')
    simp only [u0] at this
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_add, this, add_div]
  · intro r a b
    ext c
    have := hsmul 0 ![0, l b, l c] r (l a)
    simp only [u0] at this
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    rw [map_smul, this, mul_div_assoc]
  · intro a b b'
    ext c
    have := hadd 1 ![l a, 0, l c] (l b) (l b')
    simp only [u1] at this
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_add, this, add_div]
  · intro r a b
    ext c
    have := hsmul 1 ![l a, 0, l c] r (l b)
    simp only [u1] at this
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    rw [map_smul, this, mul_div_assoc]

end HodgeAtoms
