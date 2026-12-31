module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.intro.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_pullback
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map

public section
open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- On the fibre product with the universal curve each marking lifts to
a section with cotangent module the pullback of its marked line. -/
theorem exists_section_lift_cotangent
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM)
    {S : StackInGroupoids.{0}} (hS : IsDeligneMumford S)
    (s : StackInGroupoids.Hom S (stableMapDMRealization Y n β).X) :
    let P := twoFibreProductStack s p.π
    let π : StackInGroupoids.Hom P S := TauCeti.Stack.twoFiberProduct.fst.{1,0} s p.π
    let g : StackInGroupoids.Hom P p.U := TauCeti.Stack.twoFiberProduct.snd.{1,0} s p.π
    ∃ (hP : IsDeligneMumford P) (t : Fin n → StackInGroupoids.Hom S P),
      ∀ j, Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := S.toSchPseudofunctor) (G := S.toSchPseudofunctor))
        ((t j).vcomp π) (Pseudofunctor.StrongTrans.id S.toSchPseudofunctor)) ∧
        Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := S.toSchPseudofunctor) (G := p.U.toSchPseudofunctor))
          ((t j).vcomp g) (s.vcomp (p.σ j))) ∧
        Nonempty (rationalSectionPullbackTarget s hS hM
          (stableMapPsiPowerCotangentModule Y n β hM p j) ≅
          (SheafOfModules.restrictScalars.{1} (structureSheafComparison S).inv).obj
            (stackSectionCotangentModule hS hP π (t j))) := by
  intro P π g
  have hP : IsDeligneMumford P := dmStackFibreProduct_isDeligneMumford s p.π hS hM p.hU
  have cart : IsTwoCartesian (A := P) (B := p.U) (C := S)
      (D := (stableMapDMRealization Y n β).X) g π p.π s := HodgeAtoms.isTwoCartesian_snd_fst s p.π
  let e := fun j => Classical.choice (p.section_comp_proj_iso j)
  let M := (stableMapDMRealization Y n β).X.toSchPseudofunctor
  let u : S.toSchPseudofunctor ⟶ M := s
  let v : p.U.toSchPseudofunctor ⟶ M := p.π
  let w : Fin n → (M ⟶ p.U.toSchPseudofunctor) := p.σ
  let a : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 S.toSchPseudofunctor
  let b : Fin n → (S.toSchPseudofunctor ⟶ p.U.toSchPseudofunctor) := fun j => u ≫ w j
  have cell : ∀ j, Nonempty (a ≫ u ≅ b j ≫ v) := fun j =>
    ⟨Bicategory.leftUnitor u ≪≫ (Bicategory.rightUnitor u).symm ≪≫
      Bicategory.whiskerLeftIso u (e j).symm ≪≫ (Bicategory.associator u (w j) v).symm⟩
  let t : Fin n → StackInGroupoids.Hom S P := fun j =>
    TauCeti.Stack.twoFiberProduct.lift s p.π a (b j) (Classical.choice (cell j))
  refine ⟨hP,t,?_⟩
  intro j
  let snd : @Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := S.toSchPseudofunctor) (G := p.U.toSchPseudofunctor))
          ((t j).vcomp g) (s.vcomp (p.σ j)) :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd s p.π a (b j) (Classical.choice (cell j))
  exact ⟨⟨TauCeti.Stack.twoFiberProduct.liftCompFst s p.π a (b j) (Classical.choice (cell j))⟩,
    ⟨snd⟩, section_pullback_cotangent p j hS hP s π g cart (t j) snd⟩

end HodgeAtoms.Stack
