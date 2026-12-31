module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.Homology.Single

public section

open CategoryTheory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- Evaluation at the ordered wedge fixes the entire map to the shifted single complex. -/
theorem IsKoszulTopEvaluation.unique
    {A : Type u} [CommRing A] {c : ℕ} {r : Fin c → A} {T : ModuleCat.{u} A} {t : T}
    {σ τ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} (A ⧸ Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj T}
    (hσ : IsKoszulTopEvaluation A r T t σ) (hτ : IsKoszulTopEvaluation A r T t τ) :
    σ = τ := by
  let φ := dotProductEquiv A (Fin c) r
  let K := TauCeti.koszulComplex φ
  let e := ComplexShape.embeddingDownNat
  let k : ℤ := -(c : ℤ)
  let γ := K.extendXIso e (i := c) (i' := k) rfl
  let δ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) k T
  obtain ⟨p, hp, hi, h₁⟩ := IsKoszulTopEvaluation.elim A r T t σ hσ
  obtain ⟨q, hq, -, h₂⟩ := IsKoszulTopEvaluation.elim A r T t τ hτ
  have hpq : p = q := by
    apply HomologicalComplex.to_single_hom_ext (j := k)
    apply (cancel_mono δ.hom).mp
    apply (cancel_epi γ.inv).mp
    let a := (γ.inv ≫ p.f k ≫ δ.hom).hom
    let b := (γ.inv ≫ q.f k ≫ δ.hom).hom
    apply ModuleCat.hom_ext
    change a = b
    let v := Pi.basisFun A (Fin c)
    let F := a.compAlternatingMap (exteriorPower.ιMulti A c)
    let G := b.compAlternatingMap (exteriorPower.ιMulti A c)
    have hv : F v = G v := by
      have he : ⇑v = fun j => Pi.single j 1 := funext (Pi.basisFun_apply A (Fin c))
      rw [he]
      exact hp.trans hq.symm
    apply exteriorPower.linearMap_ext
    refine Module.Basis.ext_alternating v fun i hi' => ?_
    let π : Equiv.Perm (Fin c) := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi')
    change F (v ∘ π) = G (v ∘ π)
    rw [AlternatingMap.map_perm, AlternatingMap.map_perm, hv]
  subst q
  exact (cancel_epi _).mp ((cancel_epi _).mp (h₁.trans h₂.symm))

end HodgeAtoms
