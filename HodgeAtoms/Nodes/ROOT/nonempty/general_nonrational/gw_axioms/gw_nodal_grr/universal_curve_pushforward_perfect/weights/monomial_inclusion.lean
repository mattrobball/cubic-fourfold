module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.projector_absorb
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derived_monomial_coefficient

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

open scoped Classical in
/-- If a morphism `f : J ⟶ K` intertwines the descent automorphism on `Lp^* K` with the
action of the `ψ`-monomial, then composing `f` with the derived `χ`-weight projector on `K`
gives `f` when `ψ = χ` and zero otherwise. -/
theorem derivedWeightProjector_of_monomial_inclusion {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X))
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase)))
    (ψ χ : TauCeti.SplitTorus.characterGroup (Fin r))
    {J : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)}
    (f : J ⟶ K)
    (h : (trivialActionDescentPullback r Y hY).map f ≫
          (trivialActionDescentAut r Y hY K desc).hom =
        (trivialActionDescentPullback r Y hY).map f ≫
          derivedUnitAction
            (Z := (groupSchemeActionProduct
              (splitTorusOver S (ULift.{u} (Fin r))).X
              ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
               (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
            (splitTorusMonomialMultiplication
              ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
               (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ ψ)
            ((trivialActionDescentPullback r Y hY).obj K)) :
    f ≫ derivedWeightProjector r Y hY K desc χ = if ψ = χ then f else 0 := by
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
  let P := (groupSchemeActionProduct T.X Y').X
  let hTY := groupSchemeActionProduct_isDeligneMumford T Y' hY
  let p := groupSchemeActionProjectionPseudofunctor T.X Y'
  let φp := inducedEtaleRingedToposMorphism p hY hTY
  let Lp := dmStackDerivedPullback p hY hTY
  let Rp := unboundedTotalDirectImage φp
  let adj := (Sheaf.derivedPullbackDirectImageAdjunction
    (structureSheafCommRing YOver.X.toSchPseudofunctor)
    (structureSheafCommRing P.toSchPseudofunctor) φp).derivedAdj
  let F := DerivedCategory.singleFunctor (DifferentialStackModules YOver.X) 0
  let v := HodgeAtoms.Stack.etaleDerivedTensorUnitIso YOver.X
  let q := F.map (groupAlgebraCoordProj YOver.X r χ) ≫ v.inv
  have h' : Lp.map f ≫ (trivialActionDescentAut r Y hY K desc).hom =
      Lp.map f ≫ derivedUnitAction (Z := P)
        (splitTorusMonomialMultiplication Y' ψ) (Lp.obj K) := h
  have hCoact : f ≫ derivedWeightCoaction r Y hY K desc =
      f ≫ adj.homEquiv K (Lp.obj K)
        (derivedUnitAction (Z := P) (splitTorusMonomialMultiplication Y' ψ) (Lp.obj K)) := by
    rw [derivedWeightCoaction_def r Y hY K desc]
    dsimp only []
    refine (adj.homEquiv_naturality_left f
      (trivialActionDescentAut r Y hY K desc).hom).symm.trans ?_
    refine (congrArg (adj.homEquiv J (Lp.obj K)) h').trans ?_
    exact adj.homEquiv_naturality_left f
      (derivedUnitAction (Z := P) (splitTorusMonomialMultiplication Y' ψ) (Lp.obj K))
  have hCoef : adj.homEquiv K (Lp.obj K)
        (derivedUnitAction (Z := P) (splitTorusMonomialMultiplication Y' ψ) (Lp.obj K)) ≫
      (splitTorusDerivedProjectionIso r Y' hY K desc.quasicoherent).hom ≫
      (𝟙 K ⊗ₘ q) ≫ (ρ_ K).hom =
      if ψ = χ then 𝟙 K else 0 := by
    have hmc := derivedMonomial_coefficient r Y' hY K desc.quasicoherent ψ χ
    dsimp only [] at hmc
    exact hmc
  rw [derivedWeightProjector_def r Y hY K desc χ]
  change f ≫ (derivedWeightCoaction r Y hY K desc ≫
      (splitTorusDerivedProjectionIso r Y' hY K desc.quasicoherent).hom ≫
      (𝟙 K ⊗ₘ q) ≫ (ρ_ K).hom) = if ψ = χ then f else 0
  rw [← Category.assoc f (derivedWeightCoaction r Y hY K desc), hCoact,
    Category.assoc, hCoef]
  by_cases hψ : ψ = χ <;> simp [hψ]

end HodgeAtoms
