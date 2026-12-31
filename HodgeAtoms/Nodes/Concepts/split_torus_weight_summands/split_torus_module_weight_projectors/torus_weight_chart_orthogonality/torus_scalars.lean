module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback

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

/-- Scalar multiplication on a module by an endomorphism of the unit module does not depend on
whether the unit is written as the structure sheaf or as the monoidal unit. -/
theorem leftUnitor_scalar_congr {Z : StackInGroupoids.{u}} (M : DifferentialStackModules Z)
    (f : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))
    (g : 𝟙_ (DifferentialStackModules Z) ⟶ 𝟙_ (DifferentialStackModules Z)) (hg : g = f) :
    (λ_ M).inv ≫ (f ▷ M) ≫ (λ_ M).hom = (λ_ M).inv ≫ (g ▷ M) ≫ (λ_ M).hom := by
  cases hg
  rfl

/-- A product formula for endomorphisms of the structure sheaf, read for the monoidal unit. -/
theorem scalar_mul_congr {Z : StackInGroupoids.{u}}
    (a b c : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))
    (a' b' c' : 𝟙_ (DifferentialStackModules Z) ⟶ 𝟙_ (DifferentialStackModules Z))
    (ha : a' = a) (hb : b' = b) (hc : c' = c) (h : a = b ≫ c) : a' = b' ≫ c' := by
  cases ha
  cases hb
  cases hc
  exact h

/-- A family of endomorphisms of the structure sheaf is a family of endomorphisms of the monoidal
unit. -/
theorem exists_monoidalUnit_scalar {Z : StackInGroupoids.{u}} {I : Type*}
    (f : I → (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))) :
    ∃ g : I → (𝟙_ (DifferentialStackModules Z) ⟶ 𝟙_ (DifferentialStackModules Z)),
      ∀ i, g i = f i :=
  ⟨f, fun _ => rfl⟩

set_option cleanup.letToHave false in
/-- Pullback of multiplication by a torus monomial, with both endomorphisms as variables. -/
theorem dmModulePullback_map_monomial_endo {S : Scheme.{u}} (r : ℕ) (Z : StackOver S)
    (hP : IsDeligneMumford (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X)
    {R : StackInGroupoids.{u}} (hR : IsDeligneMumford R)
    (b : StackInGroupoids.Hom R (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X) (mu : TauCeti.SplitTorus.characterGroup (Fin r))
    (A : DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X)
    (t : A ⟶ A) (ht : t = (λ_ A).inv ≫ (splitTorusMonomialMultiplication Z mu ▷ A) ≫ (λ_ A).hom)
    (t' : ((dmModulePullback b hP hR).obj A) ⟶ ((dmModulePullback b hP hR).obj A))
    (ht' : t' = (λ_ ((dmModulePullback b hP hR).obj A)).inv ≫ ((dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp b (actFst Z.toBase)) mu) ▷ ((dmModulePullback b hP hR).obj A)) ≫ (λ_ ((dmModulePullback b hP hR).obj A)).hom) :
    (dmModulePullback b hP hR).map t = t' := by
  subst ht ht'
  exact dmModulePullback_map_splitTorusMonomial Z hP hR b mu A

set_option cleanup.letToHave false in
/-- Pullback of multiplication by a torus monomial along a map `b` is multiplication by the
monomial of `b`, with scalars written on the monoidal unit. -/
theorem dmModulePullback_map_monomial_scalar {S : Scheme.{u}} (r : ℕ) (Z : StackOver S)
    (hP : IsDeligneMumford (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X)
    {R : StackInGroupoids.{u}} (hR : IsDeligneMumford R)
    (b : StackInGroupoids.Hom R (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X) (mu : TauCeti.SplitTorus.characterGroup (Fin r))
    (A : DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X)
    (g : 𝟙_ (DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X) ⟶ 𝟙_ (DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X)) (hg : g = splitTorusMonomialMultiplication Z mu)
    (g' : 𝟙_ (DifferentialStackModules R) ⟶ 𝟙_ (DifferentialStackModules R)) (hg' : g' = (dmMonomialEndo (Pseudofunctor.StrongTrans.vcomp b (actFst Z.toBase)) mu)) :
    (dmModulePullback b hP hR).map ((λ_ A).inv ≫ (g ▷ A) ≫ (λ_ A).hom) = (λ_ ((dmModulePullback b hP hR).obj A)).inv ≫ (g' ▷ ((dmModulePullback b hP hR).obj A)) ≫ (λ_ ((dmModulePullback b hP hR).obj A)).hom :=
  dmModulePullback_map_monomial_endo r Z hP hR b mu A _ (leftUnitor_scalar_congr _ _ g hg).symm
    _ (leftUnitor_scalar_congr _ _ g' hg').symm

end HodgeAtoms
