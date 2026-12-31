module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.torus_monomials
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.weight_of_monomial_section
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.categorical_orthogonality
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_endomorphism

/-!
# Weight projectors and torus monomials for linearized modules
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

local notation "act[" m ", " L "]" =>
  CategoryTheory.CategoryStruct.comp (MonoidalCategoryStruct.leftUnitor L).inv
    (CategoryTheory.CategoryStruct.comp (MonoidalCategoryStruct.whiskerRight m L)
      (MonoidalCategoryStruct.leftUnitor L).hom)

/-- Two endomorphisms of `p^* H` that agree on the pullback of a map to `H` give projectors that
agree on that map. -/
theorem weightProjectorOfProjFormula_comp_congr {Z X : StackInGroupoids.{u}}
    (r : ℕ) (p : StackInGroupoids.Hom Z X) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (pf : StackProjectionFormulaData p hX hZ (groupAlgebraSheaf X r))
    (H : DifferentialStackModules X)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) H)
    (α t : (dmModulePullback p hX hZ).obj H ⟶ (dmModulePullback p hX hZ).obj H)
    {J : DifferentialStackModules X} (f : J ⟶ H)
    (h : (dmModulePullback p hX hZ).map f ≫ α = (dmModulePullback p hX hZ).map f ≫ t)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    f ≫ dmModuleWeightProjectorOfProjFormula r p hX hZ pf H hH α χ =
      f ≫ dmModuleWeightProjectorOfProjFormula r p hX hZ pf H hH t χ := by
  have h' : f ≫ (dmModulePullbackAdj p hX hZ).homEquiv H _ α =
      f ≫ (dmModulePullbackAdj p hX hZ).homEquiv H _ t :=
    ((dmModulePullbackAdj p hX hZ).homEquiv_naturality_left f α).symm.trans
      ((congrArg _ h).trans ((dmModulePullbackAdj p hX hZ).homEquiv_naturality_left f t))
  rw [dmModuleWeightProjectorOfProjFormula_def, dmModuleWeightProjectorOfProjFormula_def,
    dmModuleCoactionOfProjFormula_def, dmModuleCoactionOfProjFormula_def, dmModuleCoaction_def,
    dmModuleCoaction_def]
  generalize (dmModulePullbackAdj p hX hZ).homEquiv H _ α = a at h' ⊢
  generalize (dmModulePullbackAdj p hX hZ).homEquiv H _ t = b at h' ⊢
  rw [Category.assoc, Category.assoc, reassoc_of% h']

/-- Let the transpose of an endomorphism `t` of `p^* H` be the inclusion of the summand of `ψ` read
through the projection formula. If an endomorphism of `p^* H` agrees with `t` on the pullback of a map
to `H`, then its projector of `χ` is the identity on this map when `χ = ψ` and zero otherwise. -/
theorem weightProjectorOfProjFormula_of_coordinate {Z X : StackInGroupoids.{u}}
    (r : ℕ) (p : StackInGroupoids.Hom Z X) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (pf : StackProjectionFormulaData p hX hZ (groupAlgebraSheaf X r))
    (H : DifferentialStackModules X)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) H)
    (α t : (dmModulePullback p hX hZ).obj H ⟶ (dmModulePullback p hX hZ).obj H)
    (ψ χ : TauCeti.SplitTorus.characterGroup (Fin r)) [Decidable (χ = ψ)]
    (hm : (λ_ H).inv ≫ (groupAlgebraCoordIncl X r ψ ▷ H) ≫ (pf.moduleProjectionIso H hH).inv =
      (dmModulePullbackAdj p hX hZ).homEquiv H _ t)
    {J : DifferentialStackModules X} (f : J ⟶ H)
    (h : (dmModulePullback p hX hZ).map f ≫ α = (dmModulePullback p hX hZ).map f ≫ t) :
    f ≫ dmModuleWeightProjectorOfProjFormula r p hX hZ pf H hH α χ = if χ = ψ then f else 0 := by
  classical
  have ht : dmModuleWeightProjectorOfProjFormula r p hX hZ pf H hH t χ =
      @ite _ (χ = ψ) (Classical.propDecidable _) (𝟙 H) 0 := by
    rw [← groupAlgebraCoordIncl_whisker_comp_apply r H ψ χ,
      dmModuleWeightProjectorOfProjFormula_def, dmModuleCoactionOfProjFormula_def,
      dmModuleCoaction_def, ← hm]
    generalize pf.moduleProjectionIso H hH = e
    generalize groupAlgebraCoordApply r H χ = q
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [weightProjectorOfProjFormula_comp_congr r p hX hZ pf H hH α t f h χ, ht]
  by_cases hχ : χ = ψ <;> simp [hχ]

/-- For the projection `q` of the product of a split torus with a stack `Z`: if an endomorphism of the
pullback of `H` acts on the pullback of a map to `H` as the monomial of `ψ`, its projector of `χ` is
the identity on this map when `χ = ψ` and zero otherwise. -/
theorem weightProjectorOfProjFormula_of_monomial {S : Scheme.{u}} (r : ℕ) (Z : StackOver S)
    (hZ : IsDeligneMumford Z.X)
    (q : StackInGroupoids.Hom (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X Z.X)
    (hq : q = (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X Z))
    (pf : StackProjectionFormulaData q hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ) (groupAlgebraSheaf Z.X r))
    (hpf : HEq pf (splitTorusProjectionFormula r Z hZ))
    (H : DifferentialStackModules Z.X)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing Z.X.toSchPseudofunctor)) H)
    (α t : (dmModulePullback q hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H ⟶ (dmModulePullback q hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H)
    (ψ χ : TauCeti.SplitTorus.characterGroup (Fin r)) [Decidable (χ = ψ)]
    (g : 𝟙_ (DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X) ⟶ 𝟙_ (DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X))
    (hg : g = splitTorusMonomialMultiplication Z ψ)
    (ht : t = act[g, (dmModulePullback q hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).obj H])
    {J : DifferentialStackModules Z.X} (f : J ⟶ H)
    (h : (dmModulePullback q hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).map f ≫ α = (dmModulePullback q hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ)).map f ≫ t) :
    f ≫ dmModuleWeightProjectorOfProjFormula r q hZ (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) Z hZ) pf H hH α χ = if χ = ψ then f else 0 := by
  subst ht
  exact weightProjectorOfProjFormula_of_coordinate r q hZ _ pf H hH α _ ψ χ
    (splitTorus_hmon_scalar_of_eq r Z hZ q hq pf hpf H hH ψ g hg) f h

/-- If the endomorphism of `p^* H` given by a linearization acts on the pullback of a map to `H` as
the monomial of `ψ`, the projector of `χ` is the identity on this map when `χ = ψ` and zero
otherwise. -/
theorem moduleWeightProjector_of_monomial_inclusion {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (H : DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (hH : SheafOfModules.isQuasicoherent (ringCatSheaf (structureSheafCommRing
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor)) H)
    (lin : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY) H)
    (α : (dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2)) hY
        (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
          (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)).obj H ⟶
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2)) hY
        (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
          (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)).obj H)
    (hα : α = lin.lin.hom ≫ (dmModulePullbackCongr hY
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      (trivialDmStackGroupAction_smul_eq_proj (splitTorusOver S (ULift.{u} (Fin r))) Y)).hom.app H)
    (ψ χ : TauCeti.SplitTorus.characterGroup (Fin r)) [Decidable (χ = ψ)]
    {J : DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X} (f : J ⟶ H)
    (t : (dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2)) hY
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)).obj H ⟶
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2)) hY
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)).obj H)
    (g : 𝟙_ (DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2)).X) ⟶
      𝟙_ (DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2)).X))
    (hg : g = splitTorusMonomialMultiplication (StackOver.ofSlice Y.val Y.property.1 Y.property.2) ψ)
    (ht : t = act[g,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2)) hY
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)).obj H])
    (h : (dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2)) hY
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)).map f ≫ α =
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2)) hY
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)).map f ≫ t) :
    f ≫ moduleWeightProjector r Y hY H hH lin χ = if χ = ψ then f else 0 := by
  rw [moduleWeightProjector_eq_of_endomorphism r Y hY H hH lin χ α hα]
  exact weightProjectorOfProjFormula_of_monomial r (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY
    _ rfl _ HEq.rfl H hH α t ψ χ g hg ht f h

/-- The pullback along a map of products with a split torus that does not change the torus
coordinate takes multiplication by a torus monomial to multiplication by the same monomial. -/
theorem dmModulePullback_map_monomial_of_actFst {S : Scheme.{u}} {r : ℕ}
    (Y Z : StackOver S)
    (hY : IsDeligneMumford (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Y).X)
    (hZ : IsDeligneMumford (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X)
    (w : StackInGroupoids.Hom (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Y).X
      (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Z).X)
    (hw : w.vcomp (actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) Z.toBase) =
      actFst (G := (splitTorusOver S (ULift.{u} (Fin r))).X) Y.toBase)
    (χ : Fin r → ℤ)
    (M : DifferentialStackModules (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X Z).X) :
    (dmModulePullback w hZ hY).map act[splitTorusMonomialMultiplication Z χ, M] =
      act[splitTorusMonomialMultiplication Y χ, (dmModulePullback w hZ hY).obj M] := by
  let P := (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X Y).X
  let i : StackInGroupoids.Hom P P := Pseudofunctor.StrongTrans.id P.toSchPseudofunctor
  have : (dmModulePullback i hY hY).Faithful :=
    Functor.Faithful.of_iso (dmModulePullbackId hY).symm
  apply (dmModulePullback i hY hY).map_injective
  refine (congrArg (dmModulePullback i hY hY).map
    (dmModulePullback_map_splitTorusMonomial Z hZ hY w χ M)).trans ?_
  rw [hw]
  refine (dmModulePullback_map_dmMonomialEndo i hY hY _ χ _).trans ?_
  exact (dmModulePullback_map_splitTorusMonomial Y hY hY i χ _).symm

end HodgeAtoms
