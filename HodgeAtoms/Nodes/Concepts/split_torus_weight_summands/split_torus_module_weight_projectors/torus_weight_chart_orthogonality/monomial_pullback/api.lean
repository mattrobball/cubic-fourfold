module
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- If the pullback of the Laurent monomial along every scheme point of every étale chart,
multiplied by `n`, equals `m`, then `n` times the monomial endomorphism equals `m` times
the identity. -/
theorem dmMonomialEndo_nsmul_eq_of_pullback {S : Scheme.{u}} {r : ℕ}
    {R : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom R (schemeStack (splitTorusOver S (ULift.{u} (Fin r))).X.left))
    (χ : Fin r → ℤ) (n m : ℕ)
    (h : ∀ (U : (AlgebraicSpaceEtaleObject R.toSchPseudofunctor)ᵒᵖ)
      (j : U.unop.V.obj.Elements),
      n • (Scheme.Γ.map
        (((f.app ⟨j.1⟩).toFunctor.obj
          ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
        (splitTorusMonomial S χ) = m • 1) :
    n • dmMonomialEndo f χ = m • 𝟙 _ := by
  let F := ringCatSheaf (structureSheafCommRing R.toSchPseudofunctor)
  let J := etaleTopology R.toSchPseudofunctor
  let P := structurePresheaf R.toSchPseudofunctor
  have hval : ∀ (k : ℕ) (φ : SheafOfModules.unit F ⟶ SheafOfModules.unit F)
      (U : (AlgebraicSpaceEtaleObject R.toSchPseudofunctor)ᵒᵖ),
      ((SheafOfModules.unit F).unitHomEquiv (k • φ)).val U =
        k • ((SheafOfModules.unit F).unitHomEquiv φ).val U := by
    intro k
    induction k with
    | zero =>
        intro φ U
        simp only [zero_nsmul, SheafOfModules.unitHomEquiv_apply_coe]
        rfl
    | succ k ih =>
        intro φ U
        have hadd : ((SheafOfModules.unit F).unitHomEquiv (k • φ + φ)).val U =
            ((SheafOfModules.unit F).unitHomEquiv (k • φ)).val U +
              ((SheafOfModules.unit F).unitHomEquiv φ).val U := by
          simp only [SheafOfModules.unitHomEquiv_apply_coe]
          rfl
        rw [succ_nsmul, succ_nsmul, hadd, ih φ U]
  apply (SheafOfModules.unit F).unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  have h1id : ((SheafOfModules.unit F).unitHomEquiv (𝟙 (SheafOfModules.unit F))).val U =
      (1 : F.obj.obj U) := by
    rw [SheafOfModules.unitHomEquiv_apply_coe]
    rfl
  have h1 : ((SheafOfModules.unit F).unitHomEquiv (m • 𝟙 _)).val U =
      m • (1 : F.obj.obj U) := by
    rw [hval m (𝟙 _) U, h1id]
  rw [hval n (dmMonomialEndo f χ) U, h1, dmMonomialEndo_unitHomEquiv_val f χ U]
  change n • ((toSheafify J P).app U).hom ((dmMonomialPresheafSection f χ).val U) = m • 1
  simp only [← map_one ((toSheafify J P).app U).hom, ← map_nsmul]
  congr 1
  apply Subtype.ext
  funext j
  change n • (Scheme.Γ.map
      (((f.app ⟨j.1⟩).toFunctor.obj
        ((U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2)))).down.as).op)
      (splitTorusMonomial S χ) = m • 1
  exact h U j

open TauCeti.AlgebraicGeometry.Spaces
set_option backward.isDefEq.respectTransparency true in
/-- On the identity chart of a scheme the character endomorphism evaluates
to the sheafification of the monomial pulled back along its identity point. -/
theorem dmMonomialEndo_identity_value {S T : Scheme.{u}} {r : ℕ}
    (f : StackInGroupoids.Hom (schemeStack T) (schemeStack (splitTorusOver S (ULift.{u} (Fin r))).X.left))
    (χ : Fin r → ℤ)
    (ht : IsRepresentableWith (HoldsViaSome @Etale)
      (Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor)) :
    let X := (schemeStack T).toSchPseudofunctor
    let V : AlgebraicSpaceEtaleObject X := ⟨AlgSpace.ofScheme.obj T, Pseudofunctor.StrongTrans.id X, ht⟩
    let z := (f.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩
    ((SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X))).unitHomEquiv
      (dmMonomialEndo f χ)).val (op V) =
      (toSheafify (etaleTopology X) (structurePresheaf X)).app (op V)
        ((representedGlobalSectionsEvaluation T).symm ((Scheme.Γ.map z.down.as.op) (splitTorusMonomial S χ))) := by
  intro X V z
  rw [dmMonomialEndo_unitHomEquiv_val]
  refine congrArg ((toSheafify (etaleTopology X) (structurePresheaf X)).app (op V)) ?_
  apply (representedGlobalSectionsEvaluation T).injective
  exact ((representedGlobalSectionsEvaluation T).apply_symm_apply
    ((Scheme.Γ.map z.down.as.op) (splitTorusMonomial S χ))).symm

end HodgeAtoms
