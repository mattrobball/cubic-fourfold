module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.pieces
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_koszul_top_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.fixedComposite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalTraceRigidity.modelRigidity.api

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n
set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f

/-- A trace identified with the signed Koszul model detects endomorphisms of the
quotient even when its source is presented by an isomorphic derived direct image. -/
theorem IsKoszulTopEvaluation.quotient_rigid
    {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) :
    let I := Ideal.span (Set.range (dotProductEquiv A (Fin c) r))
    let B := A ⧸ I
    let X := Spec (CommRingCat.of A)
    let Y := Spec (CommRingCat.of B)
    let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
    let i' := Spec.map q
    let N := ModuleCat.of B (ULift.{u} B)
    let F := tilde.functor (CommRingCat.of B)
    let T := ModuleCat.of A A
    ∀ (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1)).obj
        (ModuleCat.of A (ULift.{u} B)) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) (-1 - c)).obj T),
      IsKoszulTopEvaluation A r T ((-1 : A) ^ (c * (c - 1) / 2)) σ →
      ∀ {U V : DerivedCategory X.Modules}
        (e : U ≅ R[i'].obj ((D[Y, -1]).obj (F.obj N))) (τ : U ⟶ V)
        (p : V ⟶ (D[X, -1 - c]).obj ((tilde.functor (CommRingCat.of A)).obj T))
        (v : U ⟶ U) (f : N ⟶ N),
        e.hom ≫ R[i'].map ((D[Y, -1]).map (F.map f)) = v ≫ e.hom →
        v ≫ τ = τ →
        isSchemeAffineKoszulEta r ≫ e.inv ≫ τ ≫ p = isSchemeAffineKoszulModelMap A r σ →
        f = 𝟙 N := by
  intro I B X Y q i' N F T σ hσ U V e τ p v f hn hfix he
  let η := isSchemeAffineKoszulEta r
  let z := R[i'].map ((D[Y, -1]).map (F.map f))
  let G := ModuleCat.restrictScalars.{u} q.hom
  let y := (D[X, -1]).map ((tilde.functor (CommRingCat.of A)).map (G.map f))
  have hη : η ≫ z = y ≫ η := isSchemeAffineKoszulEta_natural r f
  have hf' : G.map f = 𝟙 _ := by
    apply IsKoszulTopEvaluation.model_endomorphism_eq_id r σ hσ
    exact fixedComposite_of_intertwining y z v η e τ p
      (isSchemeAffineKoszulModelMap A r σ) hη hn hfix he
  exact G.map_injective (hf'.trans (G.map_id _).symm)

end HodgeAtoms
