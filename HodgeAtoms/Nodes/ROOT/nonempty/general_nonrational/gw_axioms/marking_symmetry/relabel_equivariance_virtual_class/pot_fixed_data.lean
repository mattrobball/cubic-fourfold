module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.satisfies_stable_map_obstruction_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.satisfies_stable_map_obstruction_theory.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_square

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- On a prescribed square we can retain all three maps used to construct the
obstruction theory, including the particular absolute lift of the target map. -/
theorem stableMapRelativePOTData_on_square_fixed (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}} (b : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ))))
    (d : ℤ) (hd : SmoothAlgebraicStackOfDimension (⟨B, b⟩ : StackOver (Spec (.of ℂ))) d)
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B) (q : StackInGroupoids.Hom C B)
    (hp : p.vcomp b = (stableMapDMRealization Y n β).toBase)
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ)))) (hq : q.vcomp b = h)
    (b' : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (eF : Cell(twoFibreProductStack p q, schemeStack (Spec (.of ℂ));
      F.vcomp (schemeStackMap Y.structureMap),
      (TauCeti.Stack.twoFiberProduct.snd p q :
        StackInGroupoids.Hom (twoFibreProductStack p q) C).vcomp h))
    (hdiag : HasSeparatedUnramifiedDiagonal p)
    (hρ : IsRepresentableWith (fun _ _ _ => True)
      (TauCeti.Stack.twoFiberProduct.snd p q :
        StackInGroupoids.Hom (twoFibreProductStack p q) C))
    (tr : SchemeNodalTraceFamily.{0}) (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q))
    (hF : IsUniversalStableMapTargetAbsoluteLift Y n β p q h F)
    (hNorm : IsNormalizedSchemeTraceFamily tr)
    (hTr : nodalTraceOnCompositeSchemeTests (U := twoFibreProductStack p q)
      (TauCeti.Stack.twoFiberProduct.fst p q) p hU hM hc system)
    (hSat : SatisfiesStableMapObstructionTheory (moduli := stableMapDMRealization Y n β)
      Y.structureMap p q hM hU hB hC h b' F eF hdiag hρ tr system hc (fun _ _ _ _ => True)) :
    ∃ D : StableMapRelativePOTData (U := twoFibreProductStack p q) Y.structureMap d
        (stableMapDMRealization Y n β) p q
        (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
        (twoFibreProductComm p q)
        (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F),
      D.b = b ∧ D.h = h ∧ D.F = F := by
  obtain ⟨a⟩ := hB.nonempty_smoothAtlas
  obtain ⟨a'⟩ := hC.nonempty_smoothAtlas
  obtain ⟨aS⟩ := (schemeStack_isDeligneMumford (Spec (.of ℂ))).isAlgebraicStack.nonempty_smoothAtlas
  have hS := (satisfiesStableMapObstructionTheory_iff (moduli := stableMapDMRealization Y n β)
    Y.structureMap p q hM hU hB hC h b' F eF hdiag hρ tr system hc (fun _ _ _ _ => True)).mp hSat
  have hW := exists_stableMapObstructionComplexWith_at_atlases Y.structureMap p q _ _ (twoFibreProductComm p q) hM hU hB hC hρ h F eF system hc
    (extra₂ := fun (pot : RelativePerfectObstructionTheory p hM hB) _ I E φ =>
      ∃ (hPres : pot.presentation = I) (eE : DerivedCategory.Q.obj pot.resolution ≅ E),
        eE.hom ≫ φ = pot.morphism ≫
          eqToHom (congrArg (fun P => P.cotangentObject hM hB) hPres))
    (fun _ I E φ hE hx => exists_relativePerfectObstructionTheory_on_stableMap_square Y n β p q hM hU hB h F hF hc I E φ hE hx.1 hx.2.1) hS a a' aS
  exact hW.elim fun pot hpot => ⟨{
    hM := hM
    hSep := (stableMapDMRealization_dm Y n β).2.1
    hFT := (stableMapDMRealization_dm Y n β).2.2
    hU := hU, hB := hB, hC := hC, h := h, b := b, F := F, eF := eF, hp := hdiag, hρ := hρ
    tr := tr, system := system, hc := hc, hB_dim := hd
    pOver := Over.homMk p hp, hpOver := rfl
    a := a, a' := a', aS := aS, pot := pot
    valid := ⟨hF, ⟨eqToIso hq⟩, ⟨eqToIso hp⟩, hNorm, hTr, hpot⟩ }, rfl, rfl, rfl⟩

end HodgeAtoms.Stack
