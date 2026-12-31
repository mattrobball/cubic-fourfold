module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_normal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_bundle_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_joint
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pullback_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_identify
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open HodgeAtoms.Stack

set_option quotPrecheck false
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
open scoped MonoidalCategory ZeroObject



open CategoryTheory.Sheaf
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

local notation "PB" => stackFiniteLocallyFree_pullback


/-- The pulled-back normal weights at an attaching mark realize the duals
of the single modules obtained from the selected tangent summands. -/
theorem bigJFixed_series_normal {F S : Scheme.{0}} {C D : StackOver S}
    (e : C = D) {U X T : StackInGroupoids.{0}}
    (hU : IsDeligneMumford U) (hX : IsDeligneMumford X)
    (hC : IsDeligneMumford C.X) (hT : IsDeligneMumford T)
    (p : StackInGroupoids.Hom U X) (r : StackInGroupoids.Hom X D.X)
    (g : StackInGroupoids.Hom C.X T) (q : StackInGroupoids.Hom T (schemeStack F))
    (ev : StackInGroupoids.Hom U (schemeStack F))
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := U.toSchPseudofunctor)
      (G := (schemeStack F).toSchPseudofunctor))
      ((((p.vcomp r).vcomp (eqToHom (congrArg StackOver.toOver e.symm)).left).vcomp g).vcomp q) ev)
    {W : Finset ℤ} (hw : 0 ∉ W) (χ : ULift.{0} (Fin 1) →₀ ℤ) (hχ : χ ≠ 0)
    (V : W → FiniteLocallyFreeSheaf F) (E : W → StackFiniteLocallyFreeModule (schemeStack F))
    (M : W → StackFiniteLocallyFreeModule D.X)
    (hm : ∀ j, PB (eqToHom (congrArg StackOver.toOver e)).left (M j) = PB g (PB q (E j)))
    (he : ∀ j, Nonempty (EtaleOf (E j) ≅ (normalChartEtaleModule F).obj (V j).obj)) :
    let κ := fun j : W => Finsupp.embDomain
      (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) (-(j.val • χ))
    let hF := schemeStack_isDeligneMumford F
    let P := fun j => (normalChartEtaleModule F).obj (V j).dual.obj
    let N := Function.extend κ (fun j => PB p (PB r (M j))) (fun _ => stackFiniteLocallyFree_zero U)
    let P' := Function.extend κ (fun j => (dmModulePullback ev hF hU).obj (P j)) (fun _ => 0)
    let R := Function.extend κ (fun j => complexDual ((DerivedCategory.singleFunctor _ 0).obj (P j)))
      (fun _ => complexDual (0 : D[schemeStack F]))
    ∀ i, FLF[P' i] ∧ Nonempty (EtaleOf (N i) ≅ (P' i).dual) ∧
      Nonempty (complexDual ((dmStackDerivedPullback ev hF hU).obj (R i)) ≅
        (DerivedCategory.singleFunctor _ 0).obj (P' i)) := by
  intro κ hF P N P' R i
  let f := ((p.vcomp r).vcomp (eqToHom (congrArg StackOver.toOver e.symm)).left).vcomp g
  obtain ⟨hv,⟨hd⟩,hs⟩ := bigJFixed_node_normal hU hT f q ev c hw χ hχ V E he i
  refine ⟨hv,?_,hs⟩
  refine ⟨?_ ≪≫ hd⟩
  have hi : Function.Injective κ := (bigJFixed_central_character hw χ hχ).1
  by_cases h : ∃ j, κ j = i
  · let j := h.choose
    have hj : κ j = i := h.choose_spec
    rw [← hj]
    change EtaleOf (Function.extend κ (fun j => PB p (PB r (M j))) _ (κ j)) ≅
      EtaleOf (Function.extend κ (fun j => PB f (PB q (E j))) _ (κ j))
    rw [hi.extend_apply,hi.extend_apply]
    exact (bigJFixed_series_identify e hU hX hC hT p r g (M j) (PB q (E j)) (hm j)).some
  · change EtaleOf (Function.extend κ (fun j => PB p (PB r (M j))) _ i) ≅
      EtaleOf (Function.extend κ (fun j => PB f (PB q (E j))) _ i)
    simp only [Function.extend,dite_eq_right h]
    exact Iso.refl _

end HodgeAtoms.Stack
