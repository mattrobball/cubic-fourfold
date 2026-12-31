module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_at_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_marks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_marks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_restrictions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coherent_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_at_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_nodal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_loop_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_action.api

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


local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
local notation "maps(" T "," w "," z "," a "," e ")" => Pseudofunctor.StrongTrans.vcomp
  (pulledFamilyMap (PrestableTheory.p T) (PrestableTheory.q T) w z a e)
  (StableMapRelativePOTData.F (PrestableTheory.theory T))

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {P₁ : PrestableTheory Y n₁ β₁} {P₂ : PrestableTheory Y n₂ β₂}
  {P : PrestableTheory Y k β} {D : StackOver (Spec (.of ℂ))}
  {γ : StackOver.Hom D P.base} {a₁ : StackOver.Hom D P₁.base} {a₂ : StackOver.Hom D P₂.base}

attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
local notation "I(" A ")" => Pseudofunctor.StrongTrans.id (StackInGroupoids.toSchPseudofunctor A)
local notation "transport(" p "," q "," η ")" =>
  pulledCurveBaseMap p I(q) η
local notation "over(" p "," r "," q "," η ")" =>
  (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) r).symm ≪≫ (pulledCurveBaseMap_over p I(q) η).symm

seal stableMapDMRealization unboundedTotalDirectImage dmStackDerivedPullback in
set_option cleanup.letToHave false in
/-- Realize the equivariant cut on compatible family squares for any
bundle complex on the target. Apply the boundary construction to the
specified coefficient, preserving the chosen model of sections. -/
theorem bigJFixed_bundle_loop {Q : StackOver (Spec (.of ℂ))} {x : StackOver.Hom Q M(Y,n₁,β₁)}
    {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)} {q : StackOver.Hom Q D}
    (μ : P.CurveModel) (μ₁ : P₁.CurveModel) (μ₂ : P₂.CurveModel)
    (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (e₁ : Cell(Q.X, P₁.B; x.left.vcomp P₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, P₂.B; y.left.vcomp P₂.p, q.left.vcomp a₂.left))
    (d : Cell(Q.X, P.B; g.left.vcomp P.p, q.left.vcomp γ.left))
    (hd : IsGluedCell μ μ₁ μ₂ G H e₁ e₂ d)
    (N : OneNodeFamily (pulledCurves γ.left P.q) (pulledCurves a₁.left P₁.q) (pulledCurves a₂.left P₂.q))
    (hn : N.IsGluingOf (m := μ.toCurveStackModel) (m₁ := μ₁.toCurveStackModel) (m₂ := μ₂.toCurveStackModel) H)
    (hQ : IsSeparatedDMFiniteType Q)
    (Z : D[schemeStack Y.scheme]) (hZ : IsBundleComplex Z) :
  let T := fun t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme) =>
    (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z
  let model := fun {n : ℕ} {α : H₂(Y)} (J : PrestableTheory Y n α)
      (u : StackOver.Hom Q M(Y,n,α)) =>
    let π : StackInGroupoids.Hom (twoFibreProductStack J.p J.q) M(Y,n,α).X := fst(J.p,J.q)
    (dmStackDerivedPullback u.left J.theory.hM hQ.1).obj
      ((R*(π,J.theory.hM,J.theory.hU)).obj
        ((dmStackDerivedPullback J.theory.F (SDM Y.scheme) J.theory.hU).obj Z))
  let z := fun l => g.left.vcomp ev(Y,k,β,𝟙 Y.over,l)
  let z₁ := fun l => x.left.vcomp ev(Y,n₁,β₁,𝟙 Y.over,l)
  let z₂ := fun l => y.left.vcomp ev(Y,n₂,β₂,𝟙 Y.over,l)
  ∀ (A B C : D[Q.X])
    (w : ∀ (l : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
      Cell(Q.X,schemeStack Y.scheme; z l,t) → (A ⟶ T t))
    (b : ∀ (l : Fin n₁) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
      Cell(Q.X,schemeStack Y.scheme; z₁ l,t) → (B ⟶ T t))
    (c : ∀ (l : Fin n₂) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)),
      Cell(Q.X,schemeStack Y.scheme; z₂ l,t) → (C ⟶ T t))
    (ew : A ≅ model P g) (eb : B ≅ model P₁ x) (ec : C ≅ model P₂ y),
    bigJFixed_model_marks hQ Z (𝟙 Y.over) g A w P μ P.theory.F ew →
    bigJFixed_model_marks hQ Z (𝟙 Y.over) x B b P₁ μ₁ P₁.theory.F eb →
    bigJFixed_model_marks hQ Z (𝟙 Y.over) y C c P₂ μ₂ P₂.theory.F ec →
    let t := x.left.vcomp value(Y,n₁,β₁,i₁)
    let π := pulledCurves γ.left P.q
    let πL := pulledCurves a₁.left P₁.q
    let πR := pulledCurves a₂.left P₂.q
    let U := twoFibreProductStack q.left π
    let L := twoFibreProductStack q.left πL
    let V := twoFibreProductStack q.left πR
    let π₀ : StackInGroupoids.Hom U Q.X := fst(q.left,π)
    let π₁ : StackInGroupoids.Hom L Q.X := fst(q.left,πL)
    let π₂ : StackInGroupoids.Hom V Q.X := fst(q.left,πR)
    let proj : StackInGroupoids.Hom (twoFibreProductStack P.p P.q) M(Y,k,β).X := fst(P.p,P.q)
    let K := pulledFamilyMap P.p P.q q.left g.left γ.left d
    let proj₁ : StackInGroupoids.Hom (twoFibreProductStack P₁.p P₁.q) M(Y,n₁,β₁).X := fst(P₁.p,P₁.q)
    let K₁ := pulledFamilyMap P₁.p P₁.q q.left x.left a₁.left e₁
    let proj₂ : StackInGroupoids.Hom (twoFibreProductStack P₂.p P₂.q) M(Y,n₂,β₂).X := fst(P₂.p,P₂.q)
    let K₂ := pulledFamilyMap P₂.p P₂.q q.left y.left a₂.left e₂
    ∀ (t₀ : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (L₀ : Cell(Q.X,schemeStack Y.scheme; z₁ i₁,t₀))
      (R₀ : Cell(Q.X,schemeStack Y.scheme; z₂ i₂,t₀))
      (_θ : Cell(Q.X,schemeStack Y.scheme; t,t₀))
      {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J)
      (η : Cell(Q.X,D.X; q.left,q.left)),
    let X : StackOver base := ⟨schemeStack Y.scheme,schemeStackMap Y.structureMap⟩
    let W := (groupSchemeActionProduct J X).X
    let pr : StackInGroupoids.Hom W (schemeStack Y.scheme) := groupSchemeActionProjectionPseudofunctor J X
    let group := actFst (G := J) X.toBase
    let point := Q.toBase.vcomp (schemeStackMap pt.left)
    let ι := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q.left ≪≫ η.symm
    ∀ (hW : IsDeligneMumford W)
      (act : StackInGroupoids.Hom W (schemeStack Y.scheme))
      (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj Z ⟶
        (dmStackDerivedPullback pr (SDM Y.scheme) hW).obj Z)
      (a₀ : A ⟶ A) (a₁' : B ⟶ B) (a₂' : C ⟶ C) (u : T t₀ ⟶ T t₀),
    (∀ (hU : IsDeligneMumford U)
      (sq : TwoCartesianSquareAt (Y := U.toSchPseudofunctor) proj g.left K π₀),
      bigJFixed_coherent_square P.p P.q q.left g.left γ.left d sq →
      bigJFixed_curve_at_square P.theory.hU P.theory.hM hU
      hQ.1 (SDM Y.scheme) hW pr act group point Z α proj P.theory.F K π₀ g.left
      transport(π,Q.X,ι) over(π,π₀,Q.X,ι) A ew a₀ sq) →
    (∀ (hL : IsDeligneMumford L)
      (sq : TwoCartesianSquareAt (Y := L.toSchPseudofunctor) proj₁ x.left K₁ π₁),
      bigJFixed_coherent_square P₁.p P₁.q q.left x.left a₁.left e₁ sq →
      bigJFixed_curve_at_square P₁.theory.hU P₁.theory.hM hL
      hQ.1 (SDM Y.scheme) hW pr act group point Z α proj₁ P₁.theory.F K₁ π₁ x.left
      transport(πL,Q.X,ι) over(πL,π₁,Q.X,ι) B eb a₁' sq) →
    (∀ (hV : IsDeligneMumford V)
      (sq : TwoCartesianSquareAt (Y := V.toSchPseudofunctor) proj₂ y.left K₂ π₂),
      bigJFixed_coherent_square P₂.p P₂.q q.left y.left a₂.left e₂ sq →
      bigJFixed_curve_at_square P₂.theory.hU P₂.theory.hM hV
      hQ.1 (SDM Y.scheme) hW pr act group point Z α proj₂ P₂.theory.F K₂ π₂ y.left
      transport(πR,Q.X,ι) over(πR,π₂,Q.X,ι) C ec a₂' sq) →
    bigJFixed_node_action hQ.1 (SDM Y.scheme) hW pr act group point Z α t₀ u →
    ∃ (l : A ⟶ B) (r : A ⟶ C) (δ' : T t₀ ⟶ A⟦(1 : ℤ)⟧),
    bigJFixed_model_restriction hQ Z g x q γ a₁ d e₁ N.l N.overL ew eb l ∧
    bigJFixed_model_restriction hQ Z g y q γ a₂ d e₂ N.r N.overR ew ec r ∧
    bigJFixed_cut_squares l r (b i₁ t₀ L₀) (c i₂ t₀ R₀) δ' a₀ a₁' a₂' u ∧
    Triangle.mk (biprod.lift l r) ((biprod.fst : B ⊞ C ⟶ B) ≫ b i₁ t₀ L₀ - (biprod.snd : B ⊞ C ⟶ C) ≫ c i₂ t₀ R₀) δ' ∈ distTriang (D[Q.X]) ∧
    (∀ (j : {j // j ≠ i₁}) (s : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (ε : Cell(Q.X,schemeStack Y.scheme; z (e (.inl j)),s))
      (η : Cell(Q.X,schemeStack Y.scheme; z₁ j.val,s)), w (e (.inl j)) s ε = l ≫ b j.val s η) ∧
    (∀ (j : {j // j ≠ i₂}) (s : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (ε : Cell(Q.X,schemeStack Y.scheme; z (e (.inr j)),s))
      (η : Cell(Q.X,schemeStack Y.scheme; z₂ j.val,s)), w (e (.inr j)) s ε = r ≫ c j.val s η) := by
  intro T model z z₁ z₂ A B C w b c ew eb ec hw hb hc
    t π πL πR U L V π₀ π₁ π₂ proj K proj₁ K₁ proj₂ K₂ t₀ L₀ R₀ θ J pt η
    X W pr group point ι hW act α a₀ a₁' a₂' u h₀ h₁ h₂ hu
  obtain ⟨hU,_⟩ := P.pulled_isProperNodalFamily hQ q g γ d
  obtain ⟨hL,_⟩ := P₁.pulled_isProperNodalFamily hQ q x a₁ e₁
  obtain ⟨hV,_⟩ := P₂.pulled_isProperNodalFamily hQ q y a₂ e₂
  obtain ⟨⟨εL⟩,⟨εR⟩,⟨ηL⟩,⟨ηR⟩⟩ := bigJFixed_cut_maps μ μ₁ μ₂ G H e₁ e₂ d hd N hn
  obtain ⟨δ,hδ,hact⟩ := bigJFixed_bundle_boundary N hQ.1 hU (K.vcomp P.theory.F) hL hV
    εL εR ηL ηR Z hZ
  obtain ⟨sq,hco⟩ := bigJFixed_coherent_pull P.p P.q q.left g.left γ.left d
  obtain ⟨i,u₀,v₀,χ,⟨hi⟩,hχ,hm⟩ := (bigJFixed_curve_at_square_iff ..).mp (h₀ hU sq hco)
  obtain ⟨sq₁,hco₁⟩ := bigJFixed_coherent_pull P₁.p P₁.q q.left x.left a₁.left e₁
  obtain ⟨iL,uL,vL,χL,⟨hiL⟩,hχL,hmL⟩ := (bigJFixed_curve_at_square_iff ..).mp (h₁ hL sq₁ hco₁)
  obtain ⟨sq₂,hco₂⟩ := bigJFixed_coherent_pull P₂.p P₂.q q.left y.left a₂.left e₂
  obtain ⟨iR,uR,vR,χR,⟨hiR⟩,hχR,hmR⟩ := (bigJFixed_curve_at_square_iff ..).mp (h₂ hV sq₂ hco₂)
  obtain ⟨b₀,hb₀,hn₀⟩ := bigJFixed_node_transport hQ.1 (SDM Y.scheme) hW pr act group point Z α t₀ u θ hu
  obtain ⟨j,s,v,⟨hj⟩,hj'⟩ := (bigJFixed_node_action_iff ..).mp hb₀
  obtain ⟨d₁⟩ := bigJFixed_target_coordinates (Y := X) (Q := Q) pt π₀ π₁ _ i iL
    (pulledCurvePiece_over q.left N.l N.overL) hi hiL u₀ uL εL
  obtain ⟨d₂⟩ := bigJFixed_target_coordinates (Y := X) (Q := Q) pt π₀ π₂ _ i iR
    (pulledCurvePiece_over q.left N.r N.overR) hi hiR u₀ uR εR
  let hj₀ := hj ≪≫ (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) point).symm
  obtain ⟨n₁⟩ := bigJFixed_target_coordinates (Y := X) (Q := Q) pt π₁ I(Q.X) _ iL j
    (pulledCurveSection_over q.left N.s N.sectionL) hiL hj₀ uL s ηL
  obtain ⟨n₂⟩ := bigJFixed_target_coordinates (Y := X) (Q := Q) pt π₂ I(Q.X) _ iR j
    (pulledCurveSection_over q.left N.t N.sectionR) hiR hj₀ uR s ηR
  have hsq := bigJFixed_target_loop_cut (Y := Y.scheme) q.left N hQ.1 hU hL hV Z _ _ _ t
    εL εR ηL ηR δ hact ι
    (Bicategory.associator (B := SchPseudofunctor.{0}) transport(π,Q.X,ι) K P.theory.F).symm
    (Bicategory.associator (B := SchPseudofunctor.{0}) transport(πL,Q.X,ι) K₁ P₁.theory.F).symm
    (Bicategory.associator (B := SchPseudofunctor.{0}) transport(πR,Q.X,ι) K₂ P₂.theory.F).symm
    χ χL χR b₀ hW pr act α i iL iR j u₀ v₀ uL vL uR vR s v
    d₁ d₂ n₁ n₂ hχ hχL hχR hj'
  obtain ⟨l,r,δ',hl,hr,rest⟩ := bigJFixed_binary_restrictions μ μ₁ μ₂ H e₁ e₂ d N hn hQ Z hZ
    A B C w b c ew eb ec ((bigJFixed_model_marks_iff ..).mp hw)
    ((bigJFixed_model_marks_iff ..).mp hb) ((bigJFixed_model_marks_iff ..).mp hc)
    hU hL hV εL εR ηL ηR δ hδ sq sq₁ sq₂ t₀ L₀ R₀ θ
    a₀ a₁' a₂' u _ _ _ b₀ hsq hm hmL hmR hn₀
  refine ⟨l,r,δ',?_,?_,rest⟩
  · exact (bigJFixed_model_restriction_iff ..).mpr ⟨hU,hL,sq,sq₁,εL,hco,hco₁,hl⟩
  · exact (bigJFixed_model_restriction_iff ..).mpr ⟨hU,hV,sq,sq₂,εR,hco,hco₂,hr⟩

end HodgeAtoms.Stack
