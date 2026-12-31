module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_component_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_loop.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections


local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "h[" T "]" => schemeStack T
local notation "π(" a "," q ")" => pulledCurves a q
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

local notation "Ground" => Spec (CommRingCat.of ℂ)
open scoped TensorProduct
open CategoryTheory.Bicategory
local notation "cm(" x ")" => CoGrothendieck.map x
variable {D Q W : StackInGroupoids.{0}}
theorem bigJFixed_loop_scalar_conjugate {x p : St[Q] ⟶ St[D]} (e : x ≅ p) (η : x ≅ x)
    (η' : p ≅ p) (he : e ≪≫ η' = η ≪≫ e)
    {Y : SchPseudofunctor.{0}} (b : St[D] ⟶ Y)
    {hG : IsGroupoidValued Y} {hS : Y.IsStack Scheme.fppfTopology}
    (L : StackFiniteLocallyFreeModule ⟨Y,hG,hS⟩)
    (T : Scheme.{0}) (u : St[Q].obj ⟨op T⟩) (r : Γ(T, ⊤))
    (h : BigJFixedLoopScalar x η b L T u r) :
    BigJFixedLoopScalar p η' b L T u r := by
  have he' : (e ≪≫ (ρ_ p).symm) ≪≫ whiskerRightIso η' (𝟙 _) = η ≪≫ e ≪≫ (ρ_ p).symm := by
    apply Iso.ext
    have ht : e.hom ≫ η'.hom = η.hom ≫ e.hom := congrArg Iso.hom he
    simp only [Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,← Category.assoc,← ht]
    bicategory
  have H := bigJFixed_loop_component_scalar (𝟙 _) (e ≪≫ (ρ_ p).symm) η' η he' b L T u r h
  have hh := (BigJFixedLoopScalar_iff p η' (𝟙 _ ≫ b) L T u r).mp H
  refine (BigJFixedLoopScalar_iff p η' b L T u r).mpr ?_
  intro ω v
  have hm : (cm(𝟙 _ ≫ b)).map ω = (cm(b)).map ω :=
    (coGrothendieck_map_ι_map (𝟙 _ ≫ b) T _).trans (coGrothendieck_map_ι_map b T _).symm
  erw [← hm]
  exact hh v

theorem bigJFixed_section_scalar {π : St[W] ⟶ St[Q]} {s : St[Q] ⟶ St[W]}
    (us : s ≫ π ≅ 𝟙 _) (q : St[Q] ⟶ St[D]) (η : π ≫ q ≅ π ≫ q)
    {Y : SchPseudofunctor.{0}} (b : St[D] ⟶ Y)
    {hG : IsGroupoidValued Y} {hS : Y.IsStack Scheme.fppfTopology}
    (L : StackFiniteLocallyFreeModule ⟨Y,hG,hS⟩)
    (T : Scheme.{0}) (x : St[Q].obj ⟨op T⟩) (r : Γ(T, ⊤))
    (h : BigJFixedLoopScalar (π ≫ q) η b L T ((s.app ⟨op T⟩).toFunctor.obj x) r) :
    BigJFixedLoopScalar q (bigJFixed_section_loop us q η) b L T x r := by
  let d := (α_ s π q).symm ≪≫ whiskerRightIso us q ≪≫ (λ_ q)
  refine bigJFixed_loop_scalar_conjugate d (whiskerLeftIso s η) _ ?_ b L T x r ?_
  · rw [bigJFixed_section_loop_eq]
    exact Iso.self_symm_id_assoc d _
  · refine (BigJFixedLoopScalar_iff _ _ _ _ _ _ _).mpr ?_
    exact (BigJFixedLoopScalar_iff (π ≫ q) η b L T _ r).mp h
end HodgeAtoms.Stack
