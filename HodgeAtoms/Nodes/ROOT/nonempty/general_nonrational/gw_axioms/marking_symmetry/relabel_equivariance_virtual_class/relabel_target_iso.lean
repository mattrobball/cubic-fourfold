module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.stable_map_relabeling_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.relabel_cube

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Given the two leg comparisons, invariance of the target under their induced lift
supplies relabelling data with the canonical projection cells. -/
theorem stableMapRelabelingDataOfTargetIso
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n))
    {B C : StackInGroupoids.{0}}
    (b : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ))))
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme))
    (iB : StackOver.Hom (⟨B, b⟩ : StackOver (Spec (.of ℂ))) ⟨B, b⟩)
    (iC : StackInGroupoids.Hom C C)
    (hiB : iB.left.IsFiberwiseEquiv) (hiC : iC.IsFiberwiseEquiv)
    (eBase : Cell(C, schemeStack (Spec (.of ℂ)); iC ≫ h, h))
    (e : Cell((stableMapDMRealization Y n β).X, B;
      (stableMapRelabelingMorphism Y n β σ).left ≫ p, p ≫ iB.left))
    (eC : Cell(C, B; iC ≫ q, q ≫ iB.left)) :
    let r : (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
        (stableMapDMRealization Y n β).X.toSchPseudofunctor :=
      (stableMapRelabelingMorphism Y n β σ).left
    let c : C.toSchPseudofunctor ⟶ C.toSchPseudofunctor := iC
    let a : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor := iB.left
    let π := twoFiberProduct.fst p q
    let ρ := twoFiberProduct.snd p q
    let w := twoFibreProductComm p q
    let L := (α_ π r p) ≪≫ whiskerLeftIso π e ≪≫ (α_ π p a).symm ≪≫ whiskerRightIso w a
    let R := (α_ ρ c q) ≪≫ whiskerLeftIso ρ eC ≪≫ (α_ ρ q a).symm
    let u := twoFiberProduct.lift p q (π ≫ r) (ρ ≫ c) (L ≪≫ R.symm)
    Nonempty (Cell(twoFibreProductStack p q, schemeStack Y.scheme; u ≫ F, F)) →
      Nonempty (StableMapRelabelingData Y n β σ b h p q F w) := by
  intro r c a π ρ w L R u hu
  exact ⟨{
    iB := iB
    iC := iC
    hiB := hiB
    hiC := hiC
    eBase := eBase
    e := e
    eC := eC
    rU := u
    eπ := twoFiberProduct.liftCompFst p q (π ≫ r) (ρ ≫ c) (L ≪≫ R.symm)
    eρ := twoFiberProduct.liftCompSnd p q (π ≫ r) (ρ ≫ c) (L ≪≫ R.symm)
    cube := relabelTwoFiberProductCube p q r c a e eC
    eF := hu }⟩

end HodgeAtoms.Stack
