module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernCapGenerator
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_n_fold_tensor_power
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.restrictLineBundleToSubstack.api
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_rational_section_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalized_tensor_section_divisor_additivity
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_tensor_rational_section
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_map_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_divisor_sub_eq_principal_divisor
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.nfold_tensor_product_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.nfold_congr_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.normalized_divisor_of_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_chart_reduced
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Additivity of the normalized section divisor in the line bundle: for invertible
`𝒪_Y`-modules `L` and `M` on a separated finite-type Deligne–Mumford stack `Y` over a
field `K`, an integral closed substack `W` of `Y`, a common power `N ≥ 1`, nonzero
rational sections `s_L` and `s_M` of the transported `N`-fold tensor powers of `L|_W`
and `M|_W`, and a normalization `a` of `W`, there is a nonzero rational section `u` of
the transported `N`-fold tensor power of `(L ⊗ M)|_W` whose normalized divisor
`div(a.nu^* u)` is the sum of the normalized divisors of `s_L` and `s_M`, where
`L ⊗ M` is the tensor product on the étale ringed site transported back to
`𝒪_Y`-modules. -/
@[blueprint "tensor_additivity_normalized_divisor_additivity"]
theorem firstChernNormalizedDivisor_tensor_additivity
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (L M : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    [hM : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) M]
    (W : IntegralClosedSubstack Y) (d : ℤ) (N : ℕ) (hN : 1 ≤ N)
    (sL : rationalSection W.W.toStack
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing W.W.toStack.toSchPseudofunctor)
          (restrictLineBundleToSubstack (ClosedSubstack.inclusionOver Y W.W).left hY.1
            (wholeIntegralClosedSubstack Y W).isDeligneMumford L) N).1))
    (hsL : sL ≠ zeroRationalSection W.W.toStack _)
    (sM : rationalSection W.W.toStack
      ((SheafOfModules.restrictScalars.{u + 1}
        (structureSheafComparison W.W.toStack).inv).obj
        (TauCeti.SheafOfModules.nFoldSheafTensorPower
          (structureSheafCommRing W.W.toStack.toSchPseudofunctor)
          (restrictLineBundleToSubstack (ClosedSubstack.inclusionOver Y W.W).left hY.1
            (wholeIntegralClosedSubstack Y W).isDeligneMumford M) N).1))
    (hsM : sM ≠ zeroRationalSection W.W.toStack _)
    (a : normalizationDatum Y W) :
    let toCommY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom
    let fromCommY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv
    let LM := fromCommY.obj (TauCeti.SheafOfModules.tensorProduct
      (structureSheafCommRing Y.X.toSchPseudofunctor) (toCommY.obj L) (toCommY.obj M))
    haveI : TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Y.X.toSchPseudofunctor))
        (toCommY.obj L) :=
      isInvertible_restrictScalars_of_isIso
        (structureSheafComparison Y.X).hom L (hM := hL)
    haveI : TauCeti.SheafOfModules.IsInvertible
        (R := TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing Y.X.toSchPseudofunctor))
        (toCommY.obj M) :=
      isInvertible_restrictScalars_of_isIso
        (structureSheafComparison Y.X).hom M (hM := hM)
    haveI : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf Y.X.toSchPseudofunctor) LM :=
      isInvertible_restrictScalars_of_isIso
        (structureSheafComparison Y.X).inv _
        (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct
          (R := structureSheafCommRing Y.X.toSchPseudofunctor)
          (M := toCommY.obj L) (N := toCommY.obj M))
    ∃ (u : rationalSection W.W.toStack
        ((SheafOfModules.restrictScalars.{u + 1}
          (structureSheafComparison W.W.toStack).inv).obj
          (TauCeti.SheafOfModules.nFoldSheafTensorPower
            (structureSheafCommRing W.W.toStack.toSchPseudofunctor)
            (restrictLineBundleToSubstack (ClosedSubstack.inclusionOver Y W.W).left hY.1
              (wholeIntegralClosedSubstack Y W).isDeligneMumford LM) N).1))
      (hu : u ≠ zeroRationalSection W.W.toStack _),
      firstChernNormalizedDivisor Y W (wholeIntegralClosedSubstack Y W).isDeligneMumford _
        (isInvertible_restrictScalars_of_isIso
          (structureSheafComparison W.W.toStack).inv _
          (hM := isInvertible_nFoldSheafTensorPower
            (structureSheafCommRing W.W.toStack.toSchPseudofunctor) _ N hN
            (hE := isInvertible_restrictLineBundleToSubstack Y hY.1 LM W)))
        u hu a d =
      firstChernNormalizedDivisor Y W (wholeIntegralClosedSubstack Y W).isDeligneMumford _
        (isInvertible_restrictScalars_of_isIso
          (structureSheafComparison W.W.toStack).inv _
          (hM := isInvertible_nFoldSheafTensorPower
            (structureSheafCommRing W.W.toStack.toSchPseudofunctor) _ N hN
            (hE := isInvertible_restrictLineBundleToSubstack Y hY.1 L W)))
        sL hsL a d +
      firstChernNormalizedDivisor Y W (wholeIntegralClosedSubstack Y W).isDeligneMumford _
        (isInvertible_restrictScalars_of_isIso
          (structureSheafComparison W.W.toStack).inv _
          (hM := isInvertible_nFoldSheafTensorPower
            (structureSheafCommRing W.W.toStack.toSchPseudofunctor) _ N hN
            (hE := isInvertible_restrictLineBundleToSubstack Y hY.1 M W)))
        sM hsM a d := by
  classical
  let T := W.W.toStackOver Y
  let X := T.X
  let V := wholeIntegralClosedSubstack Y W
  let hX := V.isDeligneMumford
  let R := structureSheafCommRing X.toSchPseudofunctor
  let φ := (ClosedSubstack.inclusionOver Y W.W).left
  let E := restrictLineBundleToSubstack φ hY.1 hX L
  let F := restrictLineBundleToSubstack φ hY.1 hX M
  let EN := (TauCeti.SheafOfModules.nFoldSheafTensorPower R E N).1
  let FN := (TauCeti.SheafOfModules.nFoldSheafTensorPower R F N).1
  let P := TauCeti.SheafOfModules.tensorProduct R EN FN
  let tr := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv
  let RY := structureSheafCommRing Y.X.toSchPseudofunctor
  let toY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).hom
  let fromY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y.X).inv
  let AY := toY.obj L
  let BY := toY.obj M
  haveI : TauCeti.SheafOfModules.IsInvertible (R := TauCeti.SheafOfModules.ringCatSheaf RY) AY :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).hom L (hM := hL)
  haveI : TauCeti.SheafOfModules.IsInvertible (R := TauCeti.SheafOfModules.ringCatSheaf RY) BY :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).hom M (hM := hM)
  let LM := fromY.obj (TauCeti.SheafOfModules.tensorProduct RY AY BY)
  haveI : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) LM :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison Y.X).inv _
      (hM := TauCeti.SheafOfModules.IsInvertible.tensorProduct (R := RY) (M := AY) (N := BY))
  let Q := (TauCeti.SheafOfModules.nFoldSheafTensorPower R
    (restrictLineBundleToSubstack φ hY.1 hX LM) N).1
  have hQ : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.toSchPseudofunctor) (tr.obj Q) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison X).inv Q
      (hM := isInvertible_nFoldSheafTensorPower R _ N hN
        (hE := isInvertible_restrictLineBundleToSubstack Y hY.1 LM W))
  have hEN : TauCeti.SheafOfModules.IsInvertible (R := TauCeti.SheafOfModules.ringCatSheaf R) EN :=
    isInvertible_nFoldSheafTensorPower R E N hN
      (hE := isInvertible_restrictLineBundleToSubstack Y hY.1 L W)
  have hFN : TauCeti.SheafOfModules.IsInvertible (R := TauCeti.SheafOfModules.ringCatSheaf R) FN :=
    isInvertible_nFoldSheafTensorPower R F N hN
      (hE := isInvertible_restrictLineBundleToSubstack Y hY.1 M W)
  haveI : TauCeti.SheafOfModules.IsInvertible (R := TauCeti.SheafOfModules.ringCatSheaf R) EN := hEN
  haveI : TauCeti.SheafOfModules.IsInvertible (R := TauCeti.SheafOfModules.ringCatSheaf R) FN := hFN
  have hP : TauCeti.SheafOfModules.IsInvertible (R := TauCeti.SheafOfModules.ringCatSheaf R) P :=
    TauCeti.SheafOfModules.IsInvertible.tensorProduct (R := R) (M := EN) (N := FN)
  have htrP : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf X.toSchPseudofunctor) (tr.obj P) :=
    isInvertible_restrictScalars_of_isIso (structureSheafComparison X).inv P (hM := hP)
  have hwhole : V.W.objects.prop = ⊤ := by
    change (ClosedSubstack.top X).objects.prop = ⊤
    exact ClosedSubstack.top_objects_prop X
  have hhall : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (z : X.toSchPseudofunctor.obj S), V.W.objects.prop S z := by
    intro S z
    rw [hwhole]
    trivial
  have hred : ∀ (D : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack D) X),
      IsRepresentableWith (HoldsViaSome @Etale) p → IsReduced D := by
    intro D p hp
    exact etaleChart_isReduced_of_integralClosedSubstack T V hhall p hp
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X) :=
    dmFiniteTypeProperStacks.pointsTopology X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points V.W.toStack) := V.irreducible
  have hsurj : Function.Surjective V.W.pointsMap :=
    ClosedSubstack.pointsMap_surjective_of_objects_top V.W hwhole
  have hcont : Continuous V.W.pointsMap :=
    (ClosedSubstack.pointsMap_embedding V.W).continuous
  have hIrr : @IrreducibleSpace (dmFiniteTypeProperStacks.points X)
      (dmFiniteTypeProperStacks.pointsTopology X) := hsurj.irreducibleSpace hcont
  let t := tensorRationalSection hX EN FN sL sM
  have ht : t ≠ zeroRationalSection X (tr.obj P) :=
    tensorRationalSection_ne_zero hX hred hIrr EN FN hEN hFN sL hsL sM hsM
  have hdiv : firstChernNormalizedDivisor Y W hX (tr.obj P) htrP t ht a d =
      firstChernNormalizedDivisor Y W hX (tr.obj EN)
        (isInvertible_restrictScalars_of_isIso (structureSheafComparison X).inv EN (hM := hEN))
        sL hsL a d +
      firstChernNormalizedDivisor Y W hX (tr.obj FN)
        (isInvertible_restrictScalars_of_isIso (structureSheafComparison X).inv FN (hM := hFN))
        sM hsM a d := by
    exact firstChernNormalizedDivisor_tensorRationalSection Y W hX EN FN
      (hEN := hEN) (hFN := hFN) sL hsL sM hsM ht a d
  have hiso : Nonempty ((tr.obj P) ≅ (tr.obj Q)) := by
    obtain ⟨e⟩ := restrictLineBundleToSubstack_tensor_iso φ hY.1 hX L M
    obtain ⟨ep⟩ := nFoldSheafTensorPower_congr R _ _ e N
    obtain ⟨ed⟩ := nonempty_nFoldSheafTensorPower_tensorProduct_iso R E F N
    exact ⟨tr.mapIso (ep ≪≫ ed).symm⟩
  obtain ⟨u, hu, heq⟩ := firstChernNormalizedDivisor_of_iso Y W hX _ _ htrP hQ hiso t ht
  exact ⟨u, hu, (heq a d).trans hdiv⟩

end HodgeAtoms.Stack
