module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_base_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_source_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_descent_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_chart_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
public meta import HodgeAtoms.Blueprint.Attr
public noncomputable section
namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "Der" X:max => DerivedCategory (DifferentialStackModules X)



/-- Compose the two descent equalities with the point and projection comparisons. -/
theorem traceKernel_chart_descent_assembly
    {Y U P W A M T : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U) (hP : IsDeligneMumford P)
    (hW : IsDeligneMumford W) (hA : IsDeligneMumford A)
    (hM : IsDeligneMumford M) (hT : IsDeligneMumford T)
    (F : St U ⟶ St Y) (l : St P ⟶ St U) (R : St A ⟶ St P)
    (m : St W ⟶ St U) (v : St A ⟶ St W) (f : St A ⟶ St Y)
    (ef : f ≅ R ≫ l ≫ F) (eL : v ≫ m ≅ R ≫ l)
    (π : St U ⟶ St M) (g : St T ⟶ St M)
    (r : St W ⟶ St M) (t a : St A ⟶ St T)
    (et : a ≅ t) (θ : (R ≫ l) ≫ π ≅ t ≫ g)
    (e : m ≫ π ≅ r) (p : v ≫ r ≅ a ≫ g)
    (hc : Bicategory.whiskerRightIso eL π ≪≫ θ ≪≫ (Bicategory.whiskerRightIso et g).symm =
      (α_ v m π) ≪≫ Bicategory.whiskerLeftIso v e ≪≫ p)
    {L D : Der Y} (α : L ⟶ D) {B N : Der U} (K : Der M)
    (b : (dmStackDerivedPullback F hY hU).obj D ⟶ B)
    (s : B ⟶ (dmStackDerivedPullback π hM hU).obj K) (d : B ⟶ N)
    {O Q : Der W} (c : (dmStackDerivedPullback m hU hW).obj N ⟶ O)
    (j : (dmStackDerivedPullback r hM hW).obj K ⟶ O)
    (i : O ⟶ Q) (q : (dmStackDerivedPullback (m ≫ F) hY hW).obj L ⟶ Q) :
    let J := dmStackDerivedPullback m hU hW
    let G := dmStackDerivedPullback v hW hA
    let H := dmStackDerivedPullback R hP hA
    let τ := ef ≪≫ (α_ R l F).symm ≪≫ Bicategory.whiskerRightIso eL.symm F ≪≫ (α_ v m F)
    let iΩ := (dmEtaleDerivedTwoMorphism hY hA ef).app D ≪≫
      (dmDerivedPullbackCompIso (l ≫ F) R hY hP hA).app D
    let dΩ := (dmDerivedPullbackCompIso F l hY hU hP).hom.app D ≫
      (dmStackDerivedPullback l hU hP).map b
    let e₀ := (dmDerivedPullbackCompIso π (R ≫ l) hM hU hA).inv.app K ≫
        (dmEtaleDerivedTwoMorphism hM hA θ).hom.app K ≫
        (dmDerivedPullbackCompIso g t hM hT hA).hom.app K
    let it := dmEtaleDerivedTwoMorphism hM hA p.symm ≪≫ dmDerivedPullbackCompIso r v hM hW hA
    let a₀ := (dmStackDerivedPullback f hY hA).map α ≫ iΩ.hom ≫ H.map dΩ ≫
      (dmDerivedPullbackCompIso l R hU hP hA).inv.app B ≫
      (dmStackDerivedPullback (R ≫ l) hU hA).map s ≫ e₀ ≫
      (dmEtaleDerivedTwoMorphism hT hA et).inv.app ((dmStackDerivedPullback g hM hT).obj K) ≫
      ((dmDerivedPullbackCompIso g a hM hT hA).symm.app K).hom
    (dmStackDerivedPullback (m ≫ F) hY hW).map α ≫
      (dmDerivedPullbackCompIso F m hY hU hW).hom.app D ≫ J.map b ≫ J.map d ≫ c ≫ i = q →
    J.map s ≫ (dmDerivedPullbackCompIso π m hM hU hW).inv.app K ≫
      (dmEtaleDerivedTwoMorphism hM hW e).hom.app K ≫ j = J.map d ≫ c →
    (dmEtaleDerivedTwoMorphism hY hA τ).hom.app L ≫
      (dmDerivedPullbackCompIso (m ≫ F) v hY hW hA).hom.app L ≫ G.map q =
    a₀ ≫ it.hom.app K ≫ G.map (j ≫ i) := by
  intro J G H τ iΩ dΩ e₀ it a₀ hd hj
  have ha := traceKernel_chart_source_paste hY hU hP hW hA F l R m v f ef eL α b s
  have hb := traceKernel_chart_base_paste hM hT hU hW hA π g v m r (R ≫ l) t a eL et θ e p hc K
  exact traceKernel_chart_descent_paste G
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd hj ha hb

end HodgeAtoms.Stack
