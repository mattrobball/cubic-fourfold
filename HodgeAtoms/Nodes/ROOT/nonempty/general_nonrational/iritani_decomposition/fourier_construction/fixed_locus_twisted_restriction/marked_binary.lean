module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.surviving_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_transport
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_eval_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.surviving_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.map_value_transport
public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)


local notation "cmp" => @CategoryStruct.comp (Over (schemeStack base)) inferInstance _ _ _
local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
/-- Normalization for three marked curve models of a single cut. -/
theorem bigJFixed_marked_binary {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} {x : StackOver.Hom Q M(Y,n₁,β₁)}
    {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)}
    (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    (Ω : DifferentialStackModules (schemeStack Y.scheme))
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y.scheme]) Ω) :
  let Z := complexDual ((DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y.scheme)) 0).obj Ω)
  let T := fun t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme) =>
    (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z
  let z := fun l => g.left.vcomp ev(Y,k,β,𝟙 Y.over,l)
  let z₁ := fun l => x.left.vcomp ev(Y,n₁,β₁,𝟙 Y.over,l)
  let z₂ := fun l => y.left.vcomp ev(Y,n₂,β₂,𝟙 Y.over,l)
  ∀ (A B C : D[Q.X])
    (w : ∀ (l : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
      Cell(Q.X,schemeStack Y.scheme; z l,t) → (A ⟶ T t))
    (b : ∀ (l : Fin n₁) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
      Cell(Q.X,schemeStack Y.scheme; z₁ l,t) → (B ⟶ T t))
    (c : ∀ (l : Fin n₂) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
      Cell(Q.X,schemeStack Y.scheme; z₂ l,t) → (C ⟶ T t)),
  bigJFixed_isMarkedPullback hQ Z (𝟙 Y.over) g A w →
  bigJFixed_isMarkedPullback hQ Z (𝟙 Y.over) x B b →
  bigJFixed_isMarkedPullback hQ Z (𝟙 Y.over) y C c →
  ∀ (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
    (L : Cell(Q.X,schemeStack Y.scheme; z₁ i₁,t))
    (R : Cell(Q.X,schemeStack Y.scheme; z₂ i₂,t)),
  ∃ (l : A ⟶ B) (r : A ⟶ C) (δ : T t ⟶ A⟦(1 : ℤ)⟧),
    Triangle.mk (biprod.lift l r) ((biprod.fst : B ⊞ C ⟶ B) ≫ b i₁ t L - (biprod.snd : B ⊞ C ⟶ C) ≫ c i₂ t R) δ ∈ distTriang _ ∧
    (∀ (j : {j // j ≠ i₁}) (s : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (ε : Cell(Q.X,schemeStack Y.scheme; z (e (.inl j)),s))
      (η : Cell(Q.X,schemeStack Y.scheme; z₁ j.val,s)), w (e (.inl j)) s ε = l ≫ b j.val s η) ∧
    (∀ (j : {j // j ≠ i₂}) (s : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (ε : Cell(Q.X,schemeStack Y.scheme; z (e (.inr j)),s))
      (η : Cell(Q.X,schemeStack Y.scheme; z₂ j.val,s)), w (e (.inr j)) s ε = r ≫ c j.val s η) := by
  intro Z T z z₁ z₂ A B C w b c hw hb hc t L R
  have hZ : IsBundleComplex Z := complexDual_isBundleComplex ⟨Ω,hΩ,⟨Iso.refl _⟩⟩
  obtain ⟨P,μ,Hw⟩ := bigJFixed_model_eval_id (Y := Y) hQ Z hZ g A w hw
  obtain ⟨P₁,μ₁,Hb⟩ := bigJFixed_model_eval_id (Y := Y) hQ Z hZ x B b hb
  obtain ⟨P₂,μ₂,Hc⟩ := bigJFixed_model_eval_id (Y := Y) hQ Z hZ y C c hc
  obtain ⟨D,a₁,a₂,_,q,γ,H,e₁,e₂,d,hd,N,hn⟩ := bigJFixed_cut_base μ μ₁ μ₂ G
  obtain ⟨hU,hU₁,hU₂,ε₁,ε₂,η₁,η₂,δ,hδ,hL,hR⟩ :=
    bigJFixed_cut_normalization μ μ₁ μ₂ G H e₁ e₂ d hd N hn hQ Ω hΩ
  have unit (x₀ : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)) :
      Cell(Q.X,schemeStack Y.scheme; x₀,x₀.vcomp (schemeStackMap (𝟙 Y.scheme))) :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) x₀).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) x₀
        (eqToIso (schemeStackMap_id_eq (X := Y.scheme)).symm)
  let incl {V : StackInGroupoids.{0}} (p : StackInGroupoids.Hom Q.X V)
      (f : StackInGroupoids.Hom V (schemeStack Y.scheme)) :=
    unit (p.vcomp f) ≪≫ Bicategory.associator (B := SchPseudofunctor.{0}) p f
      (schemeStackMap (𝟙 Y.scheme))
  let θ := incl x.left value(Y,n₁,β₁,i₁) ≪≫ L
  obtain ⟨φ,hφ⟩ := Hw q γ d hU
  obtain ⟨ψ,hψ⟩ := Hb q a₁ e₁ hU₁
  obtain ⟨χ,hχ⟩ := Hc q a₂ e₂ hU₂
  obtain ⟨ηL,eqL⟩ := hψ i₁ _ (pulledCurveSection_over q.left N.s N.sectionL)
    (bigJFixed_model_pulled x P₁ μ₁ q a₁ e₁ i₁ N.s N.sectionL hn.left_mark) t L
  obtain ⟨ηR,eqR⟩ := hχ i₂ _ (pulledCurveSection_over q.left N.t N.sectionR)
    (bigJFixed_model_pulled y P₂ μ₂ q a₂ e₂ i₂ N.t N.sectionR hn.right_mark) t R
  obtain ⟨l,r,δ',hδ',hl,hr⟩ := bigJFixed_binary_transport hδ φ ψ χ
    ((dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 θ).app Z)
    (eqL.trans (congrArg (fun a => ψ.hom ≫ a)
      (bigJFixed_mapValue_transport hQ.1 hU₁ (SDM Y.scheme) _ _ _ _ η₁ ηL θ Z)))
    (eqR.trans (congrArg (fun a => χ.hom ≫ a)
      (bigJFixed_mapValue_transport hQ.1 hU₂ (SDM Y.scheme) _ _ _ _ η₂ ηR θ Z)))
  obtain ⟨sl,sr⟩ := bigJFixed_cut_sections μ μ₁ μ₂ H N hn
  refine ⟨l,r,δ',hδ',?_,?_⟩
  · intro j u ε η
    obtain ⟨σ,o,hs,ht⟩ := sl j
    refine bigJFixed_surviving_transport (SDM Y.scheme) hQ.1 hU hU₁ _ _ _
      (pulledCurveSection q.left σ o) (pulledCurvePiece_over q.left N.l N.overL)
      ε₁ (pulledCurveSection_over q.left σ o) Z hl ?_ ?_
    · exact hψ j.val _ _ (bigJFixed_model_pulled x P₁ μ₁ q a₁ e₁ j.val σ o hs) u η
    · exact hφ _ _ _ (bigJFixed_model_piece g P μ q γ d _ σ o N.l N.overL ht) u ε
  · intro j u ε η
    obtain ⟨σ,o,hs,ht⟩ := sr j
    refine bigJFixed_surviving_transport (SDM Y.scheme) hQ.1 hU hU₂ _ _ _
      (pulledCurveSection q.left σ o) (pulledCurvePiece_over q.left N.r N.overR)
      ε₂ (pulledCurveSection_over q.left σ o) Z hr ?_ ?_
    · exact hχ j.val _ _ (bigJFixed_model_pulled y P₂ μ₂ q a₂ e₂ j.val σ o hs) u η
    · exact hφ _ _ _ (bigJFixed_model_piece g P μ q γ d _ σ o N.r N.overR ht) u ε

end HodgeAtoms.Stack
