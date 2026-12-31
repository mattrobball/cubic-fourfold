module

public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.composition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightSummandsObjData
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.restricted_descent_automorphism
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.restricted_summand

/-!
# Weight summands of two restrictions of one complex

A split torus acts trivially on `F` and `L`, and a complex on `X` with a descent restricts to both.
For a map `F ⟶ L` over `X`, the weight summands on `F` are the pullbacks of the ones on `L`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Tor(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "Desc(" k "," r "," Y "," hY "," K ")" =>
  EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (Tor(k, r)).X hY
    (trivialDmStackGroupAction Tor(k, r) Y) K
    (groupSchemeActionProduct_isDeligneMumford Tor(k, r) (OnBase Y) hY)
    (smallEtaleHasDerivedCategory _)
    (groupSchemeActionTriple_isDeligneMumford Tor(k, r) (OnBase Y) hY)
    (smallEtaleHasDerivedCategory _)
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The weight summands of the restriction to `F` are the pullbacks of the weight summands of the
restriction to `L`, compatibly with the inclusions. -/
theorem exists_weightSummandIso_of_restricted_pullback {k : Type} [Field k] {r : ℕ}
    {F L : FppfSliceStack (Spec (CommRingCat.of k))}
    (hF : IsDeligneMumford (OnBase F).X) (hL : IsDeligneMumford (OnBase L).X)
    (X : StackOver (Spec (CommRingCat.of k))) (hX : IsDeligneMumford X.X)
    (hXs : dmFiniteTypeProperStacks.IsSeparatedStack X)
    {TX V : StackInGroupoids.{0}} (hTX : IsDeligneMumford TX) (g : StackInGroupoids.Hom TX V)
    (p act : StackInGroupoids.Hom TX X.X)
    (lift : ∀ (m₁ m₂ : StackInGroupoids.Hom (groupSchemeActionProduct (Tor(k, r)).X (OnBase F)).X TX)
      (_ : m₁.vcomp g = m₂.vcomp g)
      (b : Cell((groupSchemeActionProduct (Tor(k, r)).X (OnBase F)).X, X.X;
        m₁.vcomp p, m₂.vcomp p)),
      ∃ s : Cell((groupSchemeActionProduct (Tor(k, r)).X (OnBase F)).X, TX; m₁, m₂),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) s p = b)
    (coord : StackInGroupoids.Hom (schemeStack (Tor(k, r)).X.left) V)
    (j : StackOver.Hom (OnBase F) (OnBase L)) (i : StackInGroupoids.Hom (OnBase L).X X.X)
    (m : StackInGroupoids.Hom (OnBase F).X X.X) (c : Cell((OnBase F).X, X.X; j.left.vcomp i, m))
    {K : DerivedCategory (DifferentialStackModules X.X)}
    {δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback act hX hTX).obj K}
    (descL : Desc(k, r, L, hL, (dmStackDerivedPullback i hX hL).obj K))
    (descF : Desc(k, r, F, hF, (dmStackDerivedPullback m hX hF).obj K))
    (hdL : IsRestrictedActionGroupoidIso (F := (OnBase L).X) (X := X.X)
      (TF := (groupSchemeActionProduct (Tor(k, r)).X (OnBase L)).X)
      (TX := TX) i coord g
      (actFst (G := (Tor(k, r)).X) (OnBase L).toBase)
      p act
      (groupSchemeActionProjectionPseudofunctor (Tor(k, r)).X (OnBase L))
      (trivialDmStackGroupAction Tor(k, r) L).smul hX hL hTX
      (groupSchemeActionProduct_isDeligneMumford Tor(k, r) (OnBase L) hL) K δ
      descL.descentIso)
    (hdF : IsRestrictedActionGroupoidIso (F := (OnBase F).X) (X := X.X)
      (TF := (groupSchemeActionProduct (Tor(k, r)).X (OnBase F)).X)
      (TX := TX) m coord g
      (actFst (G := (Tor(k, r)).X) (OnBase F).toBase)
      p act
      (groupSchemeActionProjectionPseudofunctor (Tor(k, r)).X (OnBase F))
      (trivialDmStackGroupAction Tor(k, r) F).smul hX hF hTX
      (groupSchemeActionProduct_isDeligneMumford Tor(k, r) (OnBase F) hF) K δ descF.descentIso)
    (V : SplitTorusWeightSummandsObjData r L hL _ descL)
    (W : SplitTorusWeightSummandsObjData r F hF _ descF)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    ∃ κ : W.summand χ ≅ (dmStackDerivedPullback j.left hL hF).obj (V.summand χ),
      κ.hom ≫ (dmStackDerivedPullback j.left hL hF).map (V.split χ).i =
        (W.split χ).i ≫ (restrictionComparison j.left i m c hX hL hF K).hom := by
  exact exists_restrictedWeightSummandIso descL descF V W
    (restrictionComparison j.left i m c hX hL hF K)
    (trivialActionDescentAut_of_restricted hF hL X hX hXs hTX g p act lift coord j i m c descL descF
      hdL hdF) χ

/-- The weight summands of the restriction to `F` are the pullbacks of the weight summands of a
complex equal to the restriction to `L`, compatibly with the inclusions. -/
theorem exists_weightSummandIso_of_restricted {k : Type} [Field k] {r : ℕ}
    {F L : FppfSliceStack (Spec (CommRingCat.of k))}
    (hF : IsDeligneMumford (OnBase F).X) (hL : IsDeligneMumford (OnBase L).X)
    (X : StackOver (Spec (CommRingCat.of k))) (hX : IsDeligneMumford X.X)
    (hXs : dmFiniteTypeProperStacks.IsSeparatedStack X)
    {TX V : StackInGroupoids.{0}} (hTX : IsDeligneMumford TX) (g : StackInGroupoids.Hom TX V)
    (p act : StackInGroupoids.Hom TX X.X)
    (lift : ∀ (m₁ m₂ : StackInGroupoids.Hom (groupSchemeActionProduct (Tor(k, r)).X (OnBase F)).X TX)
      (_ : m₁.vcomp g = m₂.vcomp g)
      (b : Cell((groupSchemeActionProduct (Tor(k, r)).X (OnBase F)).X, X.X;
        m₁.vcomp p, m₂.vcomp p)),
      ∃ s : Cell((groupSchemeActionProduct (Tor(k, r)).X (OnBase F)).X, TX; m₁, m₂),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) s p = b)
    (coord : StackInGroupoids.Hom (schemeStack (Tor(k, r)).X.left) V)
    (j : StackOver.Hom (OnBase F) (OnBase L)) (i : StackInGroupoids.Hom (OnBase L).X X.X)
    (m : StackInGroupoids.Hom (OnBase F).X X.X) (c : Cell((OnBase F).X, X.X; j.left.vcomp i, m))
    {K : DerivedCategory (DifferentialStackModules X.X)}
    {δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback act hX hTX).obj K}
    {KL : DerivedCategory (DifferentialStackModules (OnBase L).X)}
    (hKL : KL = (dmStackDerivedPullback i hX hL).obj K)
    (descL : Desc(k, r, L, hL, KL))
    (descF : Desc(k, r, F, hF, (dmStackDerivedPullback m hX hF).obj K))
    (hdL : IsRestrictedActionGroupoidIso (F := (OnBase L).X) (X := X.X)
      (TF := (groupSchemeActionProduct (Tor(k, r)).X (OnBase L)).X)
      (TX := TX) i coord g
      (actFst (G := (Tor(k, r)).X) (OnBase L).toBase)
      p act
      (groupSchemeActionProjectionPseudofunctor (Tor(k, r)).X (OnBase L))
      (trivialDmStackGroupAction Tor(k, r) L).smul hX hL hTX
      (groupSchemeActionProduct_isDeligneMumford Tor(k, r) (OnBase L) hL) K δ
      (hKL ▸ descL.descentIso))
    (hdF : IsRestrictedActionGroupoidIso (F := (OnBase F).X) (X := X.X)
      (TF := (groupSchemeActionProduct (Tor(k, r)).X (OnBase F)).X)
      (TX := TX) m coord g
      (actFst (G := (Tor(k, r)).X) (OnBase F).toBase)
      p act
      (groupSchemeActionProjectionPseudofunctor (Tor(k, r)).X (OnBase F))
      (trivialDmStackGroupAction Tor(k, r) F).smul hX hF hTX
      (groupSchemeActionProduct_isDeligneMumford Tor(k, r) (OnBase F) hF) K δ descF.descentIso)
    (V : SplitTorusWeightSummandsObjData r L hL KL descL)
    (W : SplitTorusWeightSummandsObjData r F hF _ descF)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    ∃ κ : W.summand χ ≅ (dmStackDerivedPullback j.left hL hF).obj (V.summand χ),
      κ.hom ≫ (dmStackDerivedPullback j.left hL hF).map ((V.split χ).i ≫ (eqToIso hKL).hom) =
        (W.split χ).i ≫ (restrictionComparison j.left i m c hX hL hF K).hom := by
  subst hKL
  obtain ⟨κ, hκ⟩ := exists_weightSummandIso_of_restricted_pullback hF hL X hX hXs hTX g p act lift
    coord j i m c descL descF hdL hdF V W χ
  refine ⟨κ, ?_⟩
  rw [eqToIso_refl, Iso.refl_hom, Category.comp_id]
  exact hκ

end HodgeAtoms
