module

public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
import HodgeAtoms.Nodes.Concepts.RelativeGitChamber.api
import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.tensorCompat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.tensorPow_comparison
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le
import TauCeti.AlgebraicGeometry.LineBundle.Twisted.Sections

/-!
# Invariance of sections of tensor powers of a line bundle after multiplication by a power

Two morphisms `a` and `q` from `P` to `X` and a family of morphisms from the pullback of `Lᵈ` along
`a` to its pullback along `q`, multiplicative up to characters, are given. A section of `Lᵐ` whose
two pullbacks correspond where a second section `σ` does not vanish has corresponding pullbacks
everywhere after multiplication by a power of `σ`.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

/-- The comparison of the pullback of a tensor product with the tensor product of the pullbacks
sends the pullback of `s ⊗ t` to the tensor product of the pullbacks. -/
private theorem delta_app_pullbackSectionsLE_tmulRight {Z X : Scheme.{0}} (f : Z ⟶ X)
    (M N : X.Modules) {U : X.Opens} {V : Z.Opens} (hV : V ≤ f ⁻¹ᵁ U) (t : Γ(N, U)) (s : Γ(M, U)) :
    (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) M N).app V
        (f.pullbackSectionsLE (M ⊗ N) U V hV (tmulRight M t s)) =
      tmulRight ((Scheme.Modules.pullback f).obj M) (f.pullbackSectionsLE N U V hV t)
        (f.pullbackSectionsLE M U V hV s) := by
  rw [pullbackSectionsLE_tmulRight]
  simp only [← ConcreteCategory.comp_apply, ← Hom.comp_app, Functor.Monoidal.μ_δ, Hom.id_app,
    ConcreteCategory.id_apply]

/-- The comparison of the pullback of a tensor power with the tensor power of the pullback sends the
pullback of the power of a section to the power of the pullback. -/
private theorem comparison_app_tensorPowSection {Z X : Scheme.{0}} (f : Z ⟶ X) (M : X.Modules)
    {U : X.Opens} {V : Z.Opens} (hV : V ≤ f ⁻¹ᵁ U) (s : Γ(M, U)) (k : ℕ) :
    (pullbackTensorPowComparison f M k).app V
        (f.pullbackSectionsLE (TauCeti.tensorPow M k) U V hV (tensorPowSection s k)) =
      tensorPowSection (f.pullbackSectionsLE M U V hV s) k := by
  induction k with
  | zero =>
    rw [tensorPowSection_zero, tensorPowSection_zero, pullbackTensorPowComparison_zero, pullback_η]
    exact (pullbackObjUnitIso_pullbackSectionsLE f U V hV (1 : Γ(X, U))).trans
      (map_one (f.appLE U V hV).hom)
  | succ k ih =>
    rw [tensorPowSection_succ, tensorPowSection_succ, pullbackTensorPowComparison_succ,
      Hom.comp_app, ConcreteCategory.comp_apply]
    refine (congrArg _ (delta_app_pullbackSectionsLE_tmulRight f M (TauCeti.tensorPow M k) hV
      (tensorPowSection s k) s)).trans ?_
    rw [whiskerLeft_app_tmulRight, ih]

/-- The comparisons of pullbacks of tensor powers are multiplicative on sections. -/
private theorem comparison_app_addIso {Z X : Scheme.{0}} (f : Z ⟶ X) (L : X.Modules) (m n : ℕ)
    {U : X.Opens} {V : Z.Opens} (hV : V ≤ f ⁻¹ᵁ U) (u : Γ(TauCeti.tensorPow L n, U))
    (t : Γ(TauCeti.tensorPow L m, U)) :
    (pullbackTensorPowComparison f L (n + m)).app V
        (f.pullbackSectionsLE (TauCeti.tensorPow L (n + m)) U V hV
          ((TauCeti.tensorPowAddIso L m n).hom.app U (tmulRight (TauCeti.tensorPow L m) u t))) =
      (TauCeti.tensorPowAddIso ((Scheme.Modules.pullback f).obj L) m n).hom.app V
        (tmulRight (TauCeti.tensorPow ((Scheme.Modules.pullback f).obj L) m)
          ((pullbackTensorPowComparison f L n).app V
            (f.pullbackSectionsLE (TauCeti.tensorPow L n) U V hV u))
          ((pullbackTensorPowComparison f L m).app V
            (f.pullbackSectionsLE (TauCeti.tensorPow L m) U V hV t))) := by
  have h := congrArg (fun φ => φ.app V (f.pullbackSectionsLE _ U V hV
    (tmulRight (TauCeti.tensorPow L m) u t))) (pullbackTensorPowComparison_addIso f L m n)
  simp only [Hom.comp_app, ConcreteCategory.comp_apply] at h
  rw [delta_app_pullbackSectionsLE_tmulRight, tensorHom_app_tmulRight] at h
  rw [← Scheme.Hom.pullbackSectionsLE_naturality]
  exact h

section Twisted

variable {P X : Scheme.{0}} (a q : P ⟶ X) (L : X.Modules)
  (lam : (Scheme.Modules.pullback a).obj L ⟶ (Scheme.Modules.pullback q).obj L)
  (τ : ∀ d : ℕ, (Scheme.Modules.pullback a).obj (TauCeti.tensorPow L d) ⟶
    (Scheme.Modules.pullback q).obj (TauCeti.tensorPow L d))
  (χ : ℕ → Γ(P, ⊤)) (hχ : ∀ m n, χ (n + m) = χ n * χ m)
  (hτ : ∀ (d : ℕ) (V : P.Opens)
    (u : Γ((Scheme.Modules.pullback a).obj (TauCeti.tensorPow L d), V)),
    (pullbackTensorPowComparison q L d).app V ((τ d).app V u) =
      P.presheaf.map V.leTop.op (χ d) • (TauCeti.tensorPowMap lam d).app V
        ((pullbackTensorPowComparison a L d).app V u))

include hχ hτ in
/-- A family of morphisms between the two pullbacks of the powers of `L` that is the family of
powers of one morphism up to a multiplicative family of functions is multiplicative on sections. -/
private theorem comparison_app_twist_addIso (m n : ℕ) {U : X.Opens} {V : P.Opens}
    (ha : V ≤ a ⁻¹ᵁ U) (u : Γ(TauCeti.tensorPow L n, U)) (t : Γ(TauCeti.tensorPow L m, U)) :
    (pullbackTensorPowComparison q L (n + m)).app V ((τ (n + m)).app V
        (a.pullbackSectionsLE (TauCeti.tensorPow L (n + m)) U V ha
          ((TauCeti.tensorPowAddIso L m n).hom.app U (tmulRight (TauCeti.tensorPow L m) u t)))) =
      (TauCeti.tensorPowAddIso ((Scheme.Modules.pullback q).obj L) m n).hom.app V
        (tmulRight (TauCeti.tensorPow ((Scheme.Modules.pullback q).obj L) m)
          ((pullbackTensorPowComparison q L n).app V ((τ n).app V
            (a.pullbackSectionsLE (TauCeti.tensorPow L n) U V ha u)))
          ((pullbackTensorPowComparison q L m).app V ((τ m).app V
            (a.pullbackSectionsLE (TauCeti.tensorPow L m) U V ha t)))) := by
  have h := congrArg (fun φ => φ.app V
    (tmulRight (TauCeti.tensorPow ((Scheme.Modules.pullback a).obj L) m)
      ((pullbackTensorPowComparison a L n).app V
        (a.pullbackSectionsLE (TauCeti.tensorPow L n) U V ha u))
      ((pullbackTensorPowComparison a L m).app V
        (a.pullbackSectionsLE (TauCeti.tensorPow L m) U V ha t))))
    (TauCeti.tensorPowAddIso_hom_naturality lam m n)
  simp only [Hom.comp_app, ConcreteCategory.comp_apply] at h
  rw [tensorHom_app_tmulRight] at h
  rw [hτ, hτ, hτ, comparison_app_addIso, ← h, tmulRight_smul, LinearMap.map_smul, smul_smul,
    Scheme.Modules.Hom.app_smul, hχ, map_mul]

include hχ hτ in
/-- Let `a` and `q` be morphisms from `P` to `X`, let `L` be a line bundle on `X`, and let `τ` be
morphisms from the pullbacks of the powers of `L` along `a` to those along `q`, multiplicative up to
the functions `χ`. Let `σ` be a section of a power of `L` all of whose powers have corresponding
pullbacks. If the two pullbacks of a section `t` of `Lᵐ` to the quasi-compact open `V` correspond
where the pullback of `σ` does not vanish, then the pullbacks of the product of `t` with a power of
`σ` correspond on `V`. -/
theorem exists_twist_app_mul_pow_eq [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    {U : X.Opens} {V : P.Opens} (ha : V ≤ a ⁻¹ᵁ U) (hq : V ≤ q ⁻¹ᵁ U)
    (hV : IsCompact (V : Set P)) {m d : ℕ} (t : Γ(TauCeti.tensorPow L m, U))
    (σ : Γ(TauCeti.tensorPow L d, U))
    (e : ∀ k : ℕ, TauCeti.tensorPow (TauCeti.tensorPow L d) k ⟶ TauCeti.tensorPow L (k * d))
    (hσ : ∀ k : ℕ, (τ (k * d)).app V (a.pullbackSectionsLE (TauCeti.tensorPow L (k * d)) U V ha
        ((e k).app U (tensorPowSection σ k))) =
      q.pullbackSectionsLE (TauCeti.tensorPow L (k * d)) U V hq
        ((e k).app U (tensorPowSection σ k)))
    (ht : ((Scheme.Modules.pullback q).obj (TauCeti.tensorPow L m)).presheaf.map
        (homOfLE (((Scheme.Modules.pullback q).obj (TauCeti.tensorPow L d)).nonvanishingLocus_le
          (q.pullbackSectionsLE (TauCeti.tensorPow L d) U V hq σ))).op
        ((τ m).app V (a.pullbackSectionsLE (TauCeti.tensorPow L m) U V ha t)) =
      ((Scheme.Modules.pullback q).obj (TauCeti.tensorPow L m)).presheaf.map
        (homOfLE (((Scheme.Modules.pullback q).obj (TauCeti.tensorPow L d)).nonvanishingLocus_le
          (q.pullbackSectionsLE (TauCeti.tensorPow L d) U V hq σ))).op
        (q.pullbackSectionsLE (TauCeti.tensorPow L m) U V hq t)) :
    ∃ k : ℕ, (τ (k * d + m)).app V
        (a.pullbackSectionsLE (TauCeti.tensorPow L (k * d + m)) U V ha
          ((TauCeti.tensorPowAddIso L m (k * d)).hom.app U
            (tmulRight (TauCeti.tensorPow L m) ((e k).app U (tensorPowSection σ k)) t))) =
      q.pullbackSectionsLE (TauCeti.tensorPow L (k * d + m)) U V hq
        ((TauCeti.tensorPowAddIso L m (k * d)).hom.app U
          (tmulRight (TauCeti.tensorPow L m) ((e k).app U (tensorPowSection σ k)) t)) := by
  have hinv : ∀ i : ℕ, TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible P
      ((Scheme.Modules.pullback q).obj (TauCeti.tensorPow L i)) := fun i =>
    ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback q).obj ⟨TauCeti.tensorPow L i,
      isInvertible_lineBundleTensorPow ⟨L, inferInstance⟩ i⟩).property
  have h1 := hinv m
  have h2 := hinv d
  obtain ⟨k, hk⟩ := exists_tmulRight_tensorPowSection_eq_zero
    ((Scheme.Modules.pullback q).obj (TauCeti.tensorPow L m)) hV
    (q.pullbackSectionsLE (TauCeti.tensorPow L d) U V hq σ)
    ((τ m).app V (a.pullbackSectionsLE (TauCeti.tensorPow L m) U V ha t) -
      q.pullbackSectionsLE (TauCeti.tensorPow L m) U V hq t)
    (by rw [map_sub, ht, sub_self])
  refine ⟨k, ?_⟩
  -- the comparison of the pullback of the `k`-th power of `Lᵈ` with a power of the pullback
  let ψ : TauCeti.tensorPow ((Scheme.Modules.pullback q).obj (TauCeti.tensorPow L d)) k ⟶
      TauCeti.tensorPow ((Scheme.Modules.pullback q).obj L) (k * d) :=
    inv (pullbackTensorPowComparison q (TauCeti.tensorPow L d) k) ≫
      (Scheme.Modules.pullback q).map (e k) ≫ pullbackTensorPowComparison q L (k * d)
  have hψ : ψ.app V (tensorPowSection (q.pullbackSectionsLE (TauCeti.tensorPow L d) U V hq σ) k) =
      (pullbackTensorPowComparison q L (k * d)).app V
        (q.pullbackSectionsLE (TauCeti.tensorPow L (k * d)) U V hq
          ((e k).app U (tensorPowSection σ k))) := by
    have h : pullbackTensorPowComparison q (TauCeti.tensorPow L d) k ≫ ψ =
        (Scheme.Modules.pullback q).map (e k) ≫ pullbackTensorPowComparison q L (k * d) :=
      IsIso.hom_inv_id_assoc _ _
    have h' := congrArg (fun φ => φ.app V (q.pullbackSectionsLE _ U V hq (tensorPowSection σ k))) h
    simp only [Hom.comp_app, ConcreteCategory.comp_apply] at h'
    rw [comparison_app_tensorPowSection, Scheme.Hom.pullbackSectionsLE_naturality] at h'
    exact h'
  have h0 := (tensorHom_app_tmulRight (pullbackTensorPowComparison q L m) ψ
    (tensorPowSection (q.pullbackSectionsLE (TauCeti.tensorPow L d) U V hq σ) k)
    ((τ m).app V (a.pullbackSectionsLE (TauCeti.tensorPow L m) U V ha t) -
      q.pullbackSectionsLE (TauCeti.tensorPow L m) U V hq t)).symm
  rw [hk, map_zero, hψ, map_sub, map_sub, sub_eq_zero] at h0
  refine (ConcreteCategory.bijective_of_isIso
    ((pullbackTensorPowComparison q L (k * d + m)).app V)).injective ?_
  rw [comparison_app_twist_addIso a q L lam τ χ hχ hτ, hσ k, h0, comparison_app_addIso]

end Twisted

end HodgeAtoms
