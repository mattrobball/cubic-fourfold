module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.graded_generation
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.row_transport
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.trivial_action_line_nilpotent

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `h : V ⟶ M` be flat of relative dimension `D`, and let `πV : UV ⟶ V` and `πM : UM ⟶ M`
be flat of relative dimension one with a map `w : UV ⟶ UM` over `h`. Suppose flat pullback along
`w` and `πM` is onto, and that the kernel of flat pullback along `πV` lies in the image of an
operator lowering degrees by one that commutes with flat pullback along `h`. Then flat pullback
along `h` is onto. -/
theorem flatPullback_surjective_of_row {K : Type u} [Field K]
    {M V UM UV : StackOver (Spec (CommRingCat.of K))}
    (hM : IsSeparatedDMFiniteType M) (hV : IsSeparatedDMFiniteType V)
    (hUM : IsSeparatedDMFiniteType UM) (hUV : IsSeparatedDMFiniteType UV)
    (h : StackOver.Hom V M) (hh : IsFlatMorphismDMStacks h.left) (D : ℕ)
    (dh : IsPureRelativeDimensionDMStacks h.left D)
    (πM : StackOver.Hom UM M) (hπM : IsFlatMorphismDMStacks πM.left)
    (dπM : IsPureRelativeDimensionDMStacks πM.left 1)
    (πV : StackOver.Hom UV V) (hπV : IsFlatMorphismDMStacks πV.left)
    (dπV : IsPureRelativeDimensionDMStacks πV.left 1)
    (w : StackOver.Hom UV UM) (hw : IsFlatMorphismDMStacks w.left)
    (dw : IsPureRelativeDimensionDMStacks w.left D)
    (cell : @Iso (UV.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (w.left ≫ πM.left) (πV.left ≫ h.left))
    (surjM : ∀ n : ℤ, Function.Surjective (rationalChowFlatPullback hUM hM πM hπM 1 dπM n))
    (surjw : ∀ n : ℤ, Function.Surjective (rationalChowFlatPullback hUV hUM w hw D dw n))
    (cM : ∀ n : ℤ, rationalChowGroup M.X n →ₗ[ℚ] rationalChowGroup M.X (n - 1))
    (cV : ∀ n : ℤ, rationalChowGroup V.X n →ₗ[ℚ] rationalChowGroup V.X (n - 1))
    (comm : ∀ (m : ℤ) (y : rationalChowGroup M.X m),
      cV (m + (D : ℤ)) (rationalChowFlatPullback hV hM h hh D dh m y) =
        rationalChowReindex (X := V.X) (show m - 1 + (D : ℤ) = m + (D : ℤ) - 1 by omega)
          (rationalChowFlatPullback hV hM h hh D dh (m - 1) (cM m y)))
    (kerV : ∀ (n : ℤ) (x : rationalChowGroup V.X (n - 1)),
      rationalChowFlatPullback hUV hV πV hπV 1 dπV (n - 1) x = 0 →
        ∃ y : rationalChowGroup V.X n, cV n y = x) (n : ℤ) :
    Function.Surjective (rationalChowFlatPullback hV hM h hh D dh n) := by
  let R : ∀ d : ℤ, Submodule ℚ (rationalChowGroup V.X d) := fun d => LinearMap.range
    ((rationalChowReindex (X := V.X) (show d - (D : ℤ) + (D : ℤ) = d by omega)).comp
      (rationalChowFlatPullback hV hM h hh D dh (d - (D : ℤ))))
  have mem : ∀ (d m : ℤ) (e : m + (D : ℤ) = d) (y : rationalChowGroup M.X m),
      rationalChowReindex (X := V.X) e (rationalChowFlatPullback hV hM h hh D dh m y) ∈ R d := by
    intro d m e y
    obtain rfl : m = d - (D : ℤ) := by omega
    exact ⟨y, rfl⟩
  have elim : ∀ (d : ℤ) (x : rationalChowGroup V.X d), x ∈ R d →
      ∃ (m : ℤ) (e : m + (D : ℤ) = d) (y : rationalChowGroup M.X m),
        rationalChowReindex (X := V.X) e (rationalChowFlatPullback hV hM h hh D dh m y) = x := by
    rintro d x ⟨y, hy⟩
    exact ⟨d - (D : ℤ), by omega, y, hy⟩
  obtain ⟨B, hB⟩ := exists_dim_bound_rationalChowGroup_subsingleton V hV
  have top := graded_eq_top_of_exact (A := fun d => rationalChowGroup V.X d)
    (C := fun d => rationalChowGroup UV.X (d + ((1 : ℕ) : ℤ))) cV
    (fun d => rationalChowFlatPullback hUV hV πV hπV 1 dπV d) R
    (by
      intro d x
      obtain ⟨m, rfl⟩ : ∃ m : ℤ, d = m + (D : ℤ) := ⟨d - D, by omega⟩
      obtain ⟨y', hy'⟩ := surjw (m + ((1 : ℕ) : ℤ)) (rationalChowReindex (X := UV.X)
        (show m + (D : ℤ) + ((1 : ℕ) : ℤ) = m + ((1 : ℕ) : ℤ) + (D : ℤ) by omega) x)
      obtain ⟨y, hy⟩ := surjM m y'
      refine ⟨rationalChowFlatPullback hV hM h hh D dh m y, ?_, ?_⟩
      · have h1 := mem (m + (D : ℤ)) m rfl y
        rwa [rationalChowReindex_rfl] at h1
      · have sq := rationalChowFlatPullback_square_comm hUV hUM hV hM w πV πM h cell D 1 hw dw
          hπM dπM hπV dπV hh dh m y
        rw [hy, hy'] at sq
        exact (rationalChowReindex_injective _ sq).symm)
    (fun d y hy => kerV d y hy)
    (by
      intro d x hx
      obtain ⟨m, rfl, y, rfl⟩ := elim d x hx
      rw [rationalChowReindex_rfl, comm m y]
      exact mem _ _ _ _)
    (B : ℤ) hB (n + (D : ℤ))
  intro x
  obtain ⟨m, e, y, hy⟩ := elim _ x (top.symm ▸ Submodule.mem_top)
  obtain rfl : m = n := by omega
  exact ⟨y, by rwa [rationalChowReindex_rfl] at hy⟩

end HodgeAtoms.Stack
