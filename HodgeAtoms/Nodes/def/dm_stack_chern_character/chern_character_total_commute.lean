module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».dm_stack_chern_character
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total.api
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_operation_total_commute
import HodgeAtoms.Nodes.«def».dm_stack_chern_character.chern_polynomial_operation.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped IsMulCommutative

namespace HodgeAtoms.Stack

universe u

/-- An endomorphism which lowers degrees by `l` through the maps `f m` acts on the component in
degree `a - l` through the component in degree `a`. -/
private theorem component_lowering {A : ℤ → Type*} [∀ i, AddCommGroup (A i)]
    [∀ i, Module ℚ (A i)] (D : Module.End ℚ (DirectSum ℤ A)) (l : ℤ)
    (f : ∀ m, A m →ₗ[ℚ] A (m - l))
    (hD : ∀ m γ, D (DirectSum.lof ℚ ℤ A m γ) = DirectSum.lof ℚ ℤ A (m - l) (f m γ))
    (a : ℤ) (y : DirectSum ℤ A) :
    DirectSum.component ℚ ℤ A (a - l) (D y) = f a (DirectSum.component ℚ ℤ A a y) := by
  have h : (DirectSum.component ℚ ℤ A (a - l)).comp D =
      (f a).comp (DirectSum.component ℚ ℤ A a) := by
    apply DirectSum.linearMap_ext
    intro m
    apply LinearMap.ext
    intro γ
    simp only [LinearMap.comp_apply]
    rw [hD]
    by_cases hm : m = a
    · subst hm
      rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
    · rw [DirectSum.component.of, DirectSum.component.of, dif_neg hm, dif_neg (by omega),
        map_zero]
  exact LinearMap.congr_fun h y

/-- The part of degree `-j` of an endomorphism `X` commutes with every endomorphism `D` that
lowers degrees by a fixed integer and commutes with `X`. -/
private theorem commute_of_component {A : ℤ → Type*} [∀ i, AddCommGroup (A i)]
    [∀ i, Module ℚ (A i)] (X D T : Module.End ℚ (DirectSum ℤ A)) (j l : ℤ)
    (f : ∀ m, A m →ₗ[ℚ] A (m - l))
    (hD : ∀ m γ, D (DirectSum.lof ℚ ℤ A m γ) = DirectSum.lof ℚ ℤ A (m - l) (f m γ))
    (hT : ∀ m γ, T (DirectSum.lof ℚ ℤ A m γ) = DirectSum.lof ℚ ℤ A (m - j)
      (DirectSum.component ℚ ℤ A (m - j) (X (DirectSum.lof ℚ ℤ A m γ))))
    (hX : Commute X D) : Commute T D := by
  have hidx : ∀ {a b : ℤ} (_ : a = b) (y : DirectSum ℤ A),
      DirectSum.lof ℚ ℤ A a (DirectSum.component ℚ ℤ A a y) =
        DirectSum.lof ℚ ℤ A b (DirectSum.component ℚ ℤ A b y) := by
    intro a b h y
    subst h
    rfl
  show T * D = D * T
  apply DirectSum.linearMap_ext
  intro m
  apply LinearMap.ext
  intro γ
  have h1 : T (D (DirectSum.lof ℚ ℤ A m γ)) = DirectSum.lof ℚ ℤ A (m - l - j)
      (DirectSum.component ℚ ℤ A (m - l - j) (X (D (DirectSum.lof ℚ ℤ A m γ)))) := by
    rw [hD]
    exact hT (m - l) (f m γ)
  have h2 : X (D (DirectSum.lof ℚ ℤ A m γ)) = D (X (DirectSum.lof ℚ ℤ A m γ)) :=
    LinearMap.congr_fun hX.eq (DirectSum.lof ℚ ℤ A m γ)
  have h3 : D (T (DirectSum.lof ℚ ℤ A m γ)) = DirectSum.lof ℚ ℤ A (m - j - l)
      (DirectSum.component ℚ ℤ A (m - j - l) (D (X (DirectSum.lof ℚ ℤ A m γ)))) := by
    rw [hT, hD, component_lowering D l f hD]
  exact (h1.trans (congrArg (fun y => DirectSum.lof ℚ ℤ A (m - l - j)
    (DirectSum.component ℚ ℤ A (m - l - j) y)) h2)).trans
      ((hidx (by omega) _).trans h3.symm)

section

variable {K : Type u} [Field K] (Y : StackOver (Spec (CommRingCat.of K)))
  (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack Y)

/-- The total operation of a polynomial in the Chern operations of `F` commutes with every
endomorphism that lowers degrees by a fixed integer and commutes with the Chern operations. -/
private theorem commute_polynomial_total (F : StackFiniteLocallyFreeModule Y.X) (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (P : MvPolynomial (Fin r) ℚ) (j : ℕ) (l : ℤ)
    (T D : Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup Y.X m))
    (f : ∀ m, rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - l))
    (hD : ∀ m γ, D (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - l) (f m γ))
    (hT : ∀ m γ, T (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))
        (chernPolynomialOperation Y hY F r hF P j m γ))
    (hcomm : ∀ i, Commute (chernOperationTotal Y hY F r hF i) D) : Commute T D := by
  have : IsMulCommutative (Algebra.adjoin ℚ
      (Set.range fun i : Fin r => chernOperationTotal Y hY F r hF (i + 1))) :=
    Algebra.isMulCommutative_adjoin ℚ <| by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
      exact chernOperationTotal_commute Y hY F F r r hF hF (a + 1) (b + 1)
  let X := MvPolynomial.aeval (fun i : Fin r =>
    (⟨chernOperationTotal Y hY F r hF (i + 1), Algebra.subset_adjoin ⟨i, rfl⟩⟩ :
      Algebra.adjoin ℚ
        (Set.range fun i : Fin r => chernOperationTotal Y hY F r hF (i + 1)))) P
  refine commute_of_component X.val D T j l f hD (fun m γ => ?_) ?_
  · exact (hT m γ).trans (congrArg _ (chernPolynomialOperation_apply Y hY F r hF P j m γ))
  · refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute X.property ?_).symm
    rintro _ ⟨i, rfl⟩
    exact (hcomm (i + 1)).symm

/-- The total Chern character operations of two finite locally free modules commute. -/
theorem dmStackChernCharacter_total_commute (F G : StackFiniteLocallyFreeModule Y.X) (r s : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = r)
    (hG : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (G.pullback x).rank t = s)
    (k l : ℕ) (S T : Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup Y.X m))
    (hS : ∀ m γ, S (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
        ((dmStackChernCharacter Y hY).1 F r hF k m γ))
    (hT : ∀ m γ, T (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (l : ℤ))
        ((dmStackChernCharacter Y hY).1 G s hG l m γ)) : Commute S T := by
  have hS' : ∀ m γ, S (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (k : ℤ))
        (chernPolynomialOperation Y hY F r hF (TauCeti.chernCharacterPolynomial r k) k m γ) :=
    fun m γ => (hS m γ).trans (congrArg _
      (LinearMap.congr_fun ((dmStackChernCharacter_def Y hY).1 F r hF k m) γ))
  have hT' : ∀ m γ, T (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) m γ) =
      DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (l : ℤ))
        (chernPolynomialOperation Y hY G s hG (TauCeti.chernCharacterPolynomial s l) l m γ) :=
    fun m γ => (hT m γ).trans (congrArg _
      (LinearMap.congr_fun ((dmStackChernCharacter_def Y hY).1 G s hG l m) γ))
  have h1 : ∀ i, Commute (chernOperationTotal Y hY G s hG i) S := fun i =>
    (commute_polynomial_total Y hY F r hF _ k i S (chernOperationTotal Y hY G s hG i)
      (chernOperationsDMStacks Y hY G s hG i) (chernOperationTotal_lof Y hY G s hG i) hS'
      (fun a => chernOperationTotal_commute Y hY F G r s hF hG a i)).symm
  exact (commute_polynomial_total Y hY G s hG _ l k T S
    ((dmStackChernCharacter Y hY).1 F r hF k) hS hT' h1).symm

end

end HodgeAtoms.Stack
