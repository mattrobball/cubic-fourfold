module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_criterion.cocycle_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentConormalCycleValue.api
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian

public section
open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open CocycleSections
universe w

/-- Two degree-one polynomials with the same second face and first faces
the constants a and zero represent the normalized conormal generator
modulo degree-two boundaries. -/
theorem cotangentGenerator_eq_of_faces
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B) (V : C) (a : A.obj.obj (op V)) :
    let P := presheafCotangentAugmentedStages (Sheaf.homEquiv φ)
    let K := (AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap φ)
    let L := cotangentCochainComplexOfSheafMap φ
    let e := (K.extendXIso ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv
    let f (i : Fin 2) := (P.map (SimplexCategory.δ i).op).left.right.app (op V)
    ∀ (u v : (P.obj (op (SimplexCategory.mk 1))).left.right.obj (op V)),
      f 0 u = MvPolynomial.C a → f 0 v = MvPolynomial.C 0 → f 1 u = f 1 v →
      (e ≫ L.pOpcycles (-1)).val.app (op V)
          (cotangentSheafGenerator φ 1 V u - cotangentSheafGenerator φ 1 V v) =
        (L.pOpcycles (-1)).val.app (op V) (cotangentConormalCycleValue φ V a) := by
  intro P K L e f u v hu hv huv
  let γ := e ≫ L.pOpcycles (-1)
  have hγ : K.d 2 1 ≫ γ = 0 := by
    have h := (K.extend ComplexShape.embeddingDownNat).d_pOpcycles (-2) (-1)
    have h₂ : ComplexShape.embeddingDownNat.f 2 = -2 := rfl
    have h₁ : ComplexShape.embeddingDownNat.f 1 = -1 := rfl
    rw [K.extend_d_eq ComplexShape.embeddingDownNat h₂ h₁, Category.assoc, Category.assoc] at h
    apply (cancel_epi (K.extendXIso ComplexShape.embeddingDownNat h₂).hom).mp
    rw [Limits.comp_zero]
    exact h
  rw [cotangentConormalCycleValue_eq]
  change γ.val.app (op V) _ = γ.val.app (op V)
    (cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C a)) -
     cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C 0)))
  rw [map_sub, map_sub]
  suffices eq : cocycleValue γ V u - cocycleValue γ V v =
    cocycleValue γ V (MvPolynomial.X (MvPolynomial.C a)) -
    cocycleValue γ V (MvPolynomial.X (MvPolynomial.C 0)) by
    exact (congrArg₂ (· - ·) (cocycleValue_eq γ V u) (cocycleValue_eq γ V v)).symm.trans
      (eq.trans (congrArg₂ (· - ·)
        (cocycleValue_eq γ V (MvPolynomial.X (MvPolynomial.C a)))
        (cocycleValue_eq γ V (MvPolynomial.X (MvPolynomial.C 0)))))
  rw [cocycleValue_boundary γ hγ V u, cocycleValue_boundary γ hγ V v]
  dsimp only [f, P] at hu hv huv
  rw [hu, hv, huv, sub_sub_sub_cancel_right]

end HodgeAtoms.Stack
