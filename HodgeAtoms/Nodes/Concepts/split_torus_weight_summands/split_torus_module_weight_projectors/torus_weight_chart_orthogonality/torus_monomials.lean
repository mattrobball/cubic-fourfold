module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.torus_scalars

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

set_option cleanup.letToHave false in
/-- `splitTorus_hmon` with the endomorphism of the pullback as a variable. -/
theorem splitTorus_hmon_endo {S : Scheme.{u}} (r : ℕ) (Z : StackOver S) (hZ : IsDeligneMumford Z.X)
    (H : DifferentialStackModules Z.X)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) H)
    (mu : TauCeti.SplitTorus.characterGroup (Fin r))
    (t : ((dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H) ⟶ ((dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H))
    (ht : t = (λ_ ((dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H)).inv ≫ (splitTorusMonomialMultiplication Z mu ▷ ((dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H)) ≫ (λ_ ((dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H)).hom) :
    (λ_ H).inv ≫ (groupAlgebraCoordIncl Z.X r mu ▷ H) ≫
        ((splitTorusProjectionFormula r Z hZ).moduleProjectionIso H hH).inv =
      (dmModulePullbackAdj (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).homEquiv H ((dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H) t := by
  subst ht
  exact splitTorus_hmon r Z hZ H hH mu

set_option cleanup.letToHave false in
/-- `splitTorus_hmon` with the scalar written on the monoidal unit. -/
theorem splitTorus_hmon_scalar {S : Scheme.{u}} (r : ℕ) (Z : StackOver S) (hZ : IsDeligneMumford Z.X)
    (H : DifferentialStackModules Z.X)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) H)
    (mu : TauCeti.SplitTorus.characterGroup (Fin r))
    (g : 𝟙_ (DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X) ⟶ 𝟙_ (DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X))
    (hg : g = splitTorusMonomialMultiplication Z mu) :
    (λ_ H).inv ≫ (groupAlgebraCoordIncl Z.X r mu ▷ H) ≫
        ((splitTorusProjectionFormula r Z hZ).moduleProjectionIso H hH).inv =
      (dmModulePullbackAdj (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).homEquiv H ((dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H)
        ((λ_ ((dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H)).inv ≫ (g ▷ ((dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H)) ≫ (λ_ ((dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z) hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H)).hom) :=
  by
  exact splitTorus_hmon_endo r Z hZ H hH mu _ (leftUnitor_scalar_congr _ _ g hg).symm

set_option cleanup.letToHave false in
/-- `splitTorus_hmon_scalar` with the projection and its projection formula as variables. -/
theorem splitTorus_hmon_scalar_of_eq {S : Scheme.{u}} (r : ℕ) (Z : StackOver S) (hZ : IsDeligneMumford Z.X)
    (q : StackInGroupoids.Hom (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X Z.X) (hq : q = (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z))
    (pf : StackProjectionFormulaData q hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ) (groupAlgebraSheaf Z.X r))
    (hpf : HEq pf (splitTorusProjectionFormula r Z hZ))
    (H : DifferentialStackModules Z.X)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) H)
    (mu : TauCeti.SplitTorus.characterGroup (Fin r))
    (g : 𝟙_ (DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X) ⟶ 𝟙_ (DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X))
    (hg : g = splitTorusMonomialMultiplication Z mu) :
    (λ_ H).inv ≫ (groupAlgebraCoordIncl Z.X r mu ▷ H) ≫ (pf.moduleProjectionIso H hH).inv =
      (dmModulePullbackAdj q hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).homEquiv H ((dmModulePullback q hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H)
        ((λ_ ((dmModulePullback q hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H)).inv ≫ (g ▷ ((dmModulePullback q hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H)) ≫ (λ_ ((dmModulePullback q hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H)).hom) := by
  subst hq
  obtain rfl := eq_of_heq hpf
  with_reducible exact splitTorus_hmon_scalar r Z hZ H hH mu g hg

set_option cleanup.letToHave false in
/-- `splitTorus_hmon_scalar_of_eq` for a stack given by its two components. -/
theorem splitTorus_hmon_components {S : Scheme.{u}} (r : ℕ) {X : StackInGroupoids.{u}}
    {toBase : StackInGroupoids.Hom X (schemeStack S)} (hX : IsDeligneMumford X)
    (q : StackInGroupoids.Hom (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S)).X X) (hq : q = (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S)))
    (pf : StackProjectionFormulaData q hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX) (groupAlgebraSheaf X r))
    (hpf : HEq pf (splitTorusProjectionFormula r (⟨X, toBase⟩ : StackOver S) hX))
    (H : DifferentialStackModules X)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) H)
    (mu : TauCeti.SplitTorus.characterGroup (Fin r))
    (g : 𝟙_ (DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S)).X) ⟶ 𝟙_ (DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X (⟨X, toBase⟩ : StackOver S)).X))
    (hg : g = splitTorusMonomialMultiplication (⟨X, toBase⟩ : StackOver S) mu) :
    (λ_ H).inv ≫ (groupAlgebraCoordIncl X r mu ▷ H) ≫ (pf.moduleProjectionIso H hH).inv =
      (dmModulePullbackAdj q hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)).homEquiv H ((dmModulePullback q hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)).obj H)
        ((λ_ ((dmModulePullback q hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)).obj H)).inv ≫ (g ▷ ((dmModulePullback q hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)).obj H)) ≫ (λ_ ((dmModulePullback q hX (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (⟨X, toBase⟩ : StackOver S) hX)).obj H)).hom) := by
  subst hq
  obtain rfl := eq_of_heq hpf
  have hA := splitTorus_hmon_scalar r (⟨X, toBase⟩ : StackOver S) hX H hH mu g hg
  dsimp +instances only at hA ⊢
  refine Eq.trans ?_ (hA.trans ?_)
  · with_reducible rfl
  · with_reducible rfl

end HodgeAtoms
