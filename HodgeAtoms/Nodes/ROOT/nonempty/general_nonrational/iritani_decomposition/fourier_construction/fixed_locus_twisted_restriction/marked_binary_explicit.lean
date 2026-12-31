module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.surviving_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_boundary
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_eval_explicit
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


local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
local notation "maps(" T "," w "," z "," a "," e ")" => Pseudofunctor.StrongTrans.vcomp
  (pulledFamilyMap (PrestableTheory.p T) (PrestableTheory.q T) w z a e)
  (StableMapRelativePOTData.F (PrestableTheory.theory T))

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {P₁ : PrestableTheory Y n₁ β₁} {P₂ : PrestableTheory Y n₂ β₂}
  {P : PrestableTheory Y k β} {D : StackOver (Spec (.of ℂ))}
  {γ : StackOver.Hom D P.base} {a₁ : StackOver.Hom D P₁.base} {a₂ : StackOver.Hom D P₂.base}

-- Instance search for the shifted boundary must identify the underlying sheaf category.
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Transport a specified cut triangle to the three marked models.
The equations retain both restriction maps, the boundary, and all three
base changes used in the transport. -/
theorem bigJFixed_marked_binary_explicit {Q : StackOver (Spec (.of ℂ))} {x : StackOver.Hom Q M(Y,n₁,β₁)}
    {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)} {q : StackOver.Hom Q D}
    (μ : P.CurveModel) (μ₁ : P₁.CurveModel) (μ₂ : P₂.CurveModel)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (e₁ : Cell(Q.X, P₁.B; x.left.vcomp P₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, P₂.B; y.left.vcomp P₂.p, q.left.vcomp a₂.left))
    (d : Cell(Q.X, P.B; g.left.vcomp P.p, q.left.vcomp γ.left))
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
  let marked := fun {k : ℕ} {β : H₂(Y)} (J : PrestableTheory Y k β) (μ : J.CurveModel)
      (i : Y.over ⟶ Y.over)
      (x : StackOver.Hom Q M(Y,k,β)) (E : D[Q.X])
      (v : ∀ (j : Fin k) (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme)), Cell(Q.X,schemeStack Y.scheme; x.left.vcomp ev(Y,k,β,i,j),t) → (E ⟶ T t)) =>
    let M₀ := M(Y,k,β).X
    let U := twoFibreProductStack J.p J.q
    let π : StackInGroupoids.Hom U M₀ := fst(J.p,J.q)
    fun (F : StackInGroupoids.Hom U (schemeStack Y.scheme))
      (e : E ≅ (dmStackDerivedPullback x.left J.theory.hM hQ.1).obj
        ((R*(π,J.theory.hM,J.theory.hU)).obj
          ((dmStackDerivedPullback F (SDM Y.scheme) J.theory.hU).obj Z))) =>
      ∀ j : Fin k,
      let y := value(Y,k,β,j).vcomp (schemeStackMap i.left)
      ∃ (s : StackInGroupoids.Hom M₀ U)
        (c : Cell(M₀,M₀; Pseudofunctor.StrongTrans.id M₀.toSchPseudofunctor, s.vcomp π))
        (η : Cell(M₀,schemeStack Y.scheme; s.vcomp F, y)),
        (∀ (S : Scheme.{0}) (d : M₀.toSchPseudofunctor.obj ⟨op S⟩),
          μ.point J.p S (fib[s,⟨op S⟩].obj d) ≫
            μ.familyMap (fib[J.p,⟨op S⟩].map ((c.inv.as.app ⟨op S⟩).toNatTrans.app d)) =
          (μ.family (fib[J.p,⟨op S⟩].obj d)).marking j) ∧
        ∀ (t : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
          (ζ : Cell(Q.X,schemeStack Y.scheme; x.left.vcomp y,t)),
        v j t ζ = e.hom ≫ (dmStackDerivedPullback x.left J.theory.hM hQ.1).map
          (mapValue J.theory.hM J.theory.hU (SDM Y.scheme) π F s c η Z) ≫
          ((dmDerivedPullbackCompIso y x.left (SDM Y.scheme) J.theory.hM hQ.1).symm ≪≫
            dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 ζ).hom.app Z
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
    marked P μ (𝟙 Y.over) g A w P.theory.F ew →
    marked P₁ μ₁ (𝟙 Y.over) x B b P₁.theory.F eb →
    marked P₂ μ₂ (𝟙 Y.over) y C c P₂.theory.F ec →
    let f := maps(P,q.left,g.left,γ.left,d)
    let f₁ := maps(P₁,q.left,x.left,a₁.left,e₁)
    let f₂ := maps(P₂,q.left,y.left,a₂.left,e₂)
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
    ∀ (hU : IsDeligneMumford U) (hL : IsDeligneMumford L) (hV : IsDeligneMumford V)
    (ε₁ : Cell(twoFibreProductStack q.left (pulledCurves a₁.left P₁.q), schemeStack Y.scheme;
      (pulledCurvePiece q.left N.l N.overL).vcomp f, f₁))
    (ε₂ : Cell(twoFibreProductStack q.left (pulledCurves a₂.left P₂.q), schemeStack Y.scheme;
      (pulledCurvePiece q.left N.r N.overR).vcomp f, f₂))
    (η₁ : Cell(Q.X, schemeStack Y.scheme; (pulledCurveSection q.left N.s N.sectionL).vcomp f₁, t))
    (η₂ : Cell(Q.X, schemeStack Y.scheme; (pulledCurveSection q.left N.t N.sectionR).vcomp f₂, t)),
    let r := pulledCurvePiece q.left N.l N.overL
    let r' := pulledCurvePiece q.left N.r N.overR
    let dl := pulledCurvePiece_over q.left N.l N.overL
    let dr := pulledCurvePiece_over q.left N.r N.overR
    let left := (mapRestriction hQ.1 hU hL (SDM Y.scheme) π₀ f r dl ε₁ Z)
    let right := (mapRestriction hQ.1 hU hV (SDM Y.scheme) π₀ f r' dr ε₂ Z)
    let v₁ := mapValue hQ.1 hL (SDM Y.scheme) π₁ f₁ (pulledCurveSection q.left N.s N.sectionL)
      (pulledCurveSection_over q.left N.s N.sectionL) η₁ Z
    let v₂ := mapValue hQ.1 hV (SDM Y.scheme) π₂ f₂ (pulledCurveSection q.left N.t N.sectionR)
      (pulledCurveSection_over q.left N.t N.sectionR) η₂ Z
    ∀ δ : (dmStackDerivedPullback t (SDM Y.scheme) hQ.1).obj Z ⟶
      ((R*(π₀,hQ.1,hU)).obj ((dmStackDerivedPullback f (SDM Y.scheme) hU).obj Z))⟦(1 : ℤ)⟧,
    Triangle.mk (biprod.lift left right) (biprod.desc v₁ (-v₂)) δ ∈ distTriang _ →
    let proj : StackInGroupoids.Hom (twoFibreProductStack P.p P.q) M(Y,k,β).X := fst(P.p,P.q)
    let K := pulledFamilyMap P.p P.q q.left g.left γ.left d
    let proj₁ : StackInGroupoids.Hom (twoFibreProductStack P₁.p P₁.q) M(Y,n₁,β₁).X := fst(P₁.p,P₁.q)
    let K₁ := pulledFamilyMap P₁.p P₁.q q.left x.left a₁.left e₁
    let proj₂ : StackInGroupoids.Hom (twoFibreProductStack P₂.p P₂.q) M(Y,n₂,β₂).X := fst(P₂.p,P₂.q)
    let K₂ := pulledFamilyMap P₂.p P₂.q q.left y.left a₂.left e₂
    ∀ (sq : TwoCartesianSquareAt (Y := U.toSchPseudofunctor) proj g.left K π₀)
      (sq₁ : TwoCartesianSquareAt (Y := L.toSchPseudofunctor) proj₁ x.left K₁ π₁)
      (sq₂ : TwoCartesianSquareAt (Y := V.toSchPseudofunctor) proj₂ y.left K₂ π₂)
       (t₀ : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
    (L : Cell(Q.X,schemeStack Y.scheme; z₁ i₁,t₀))
    (R : Cell(Q.X,schemeStack Y.scheme; z₂ i₂,t₀))
    (θ : Cell(Q.X,schemeStack Y.scheme; t,t₀)),
    ∃ (φ : A ≅ (R*(π₀,hQ.1,hU)).obj ((dmStackDerivedPullback f (SDM Y.scheme) hU).obj Z))
      (ψ : B ≅ (R*(π₁,hQ.1,hL)).obj ((dmStackDerivedPullback f₁ (SDM Y.scheme) hL).obj Z))
      (χ : C ≅ (R*(π₂,hQ.1,hV)).obj ((dmStackDerivedPullback f₂ (SDM Y.scheme) hV).obj Z))
       (l : A ⟶ B) (r : A ⟶ C) (δ' : T t₀ ⟶ A⟦(1 : ℤ)⟧),
    φ.hom = ew.hom ≫ mapBaseChange P.theory.hM P.theory.hU hU (SDM Y.scheme)
      proj P.theory.F K hQ.1 (cartesianSquareCell sq).symm (Iso.refl _) Z ∧
    ψ.hom = eb.hom ≫ mapBaseChange P₁.theory.hM P₁.theory.hU hL (SDM Y.scheme)
      proj₁ P₁.theory.F K₁ hQ.1 (cartesianSquareCell sq₁).symm (Iso.refl _) Z ∧
    χ.hom = ec.hom ≫ mapBaseChange P₂.theory.hM P₂.theory.hU hV (SDM Y.scheme)
      proj₂ P₂.theory.F K₂ hQ.1 (cartesianSquareCell sq₂).symm (Iso.refl _) Z ∧
    l ≫ ψ.hom = φ.hom ≫ left ∧ r ≫ χ.hom = φ.hom ≫ right ∧
    δ' = ((dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 θ).app Z).inv ≫ δ ≫ φ.inv⟦(1 : ℤ)⟧' ∧
    Triangle.mk (biprod.lift l r) ((biprod.fst : B ⊞ C ⟶ B) ≫ b i₁ t₀ L - (biprod.snd : B ⊞ C ⟶ C) ≫ c i₂ t₀ R) δ' ∈ distTriang _ ∧
    (∀ (j : {j // j ≠ i₁}) (s : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (ε : Cell(Q.X,schemeStack Y.scheme; z (e (.inl j)),s))
      (η : Cell(Q.X,schemeStack Y.scheme; z₁ j.val,s)), w (e (.inl j)) s ε = l ≫ b j.val s η) ∧
    (∀ (j : {j // j ≠ i₂}) (s : StackInGroupoids.Hom Q.X (schemeStack Y.scheme))
      (ε : Cell(Q.X,schemeStack Y.scheme; z (e (.inr j)),s))
      (η : Cell(Q.X,schemeStack Y.scheme; z₂ j.val,s)), w (e (.inr j)) s ε = r ≫ c j.val s η) := by
  intro T model marked z z₁ z₂ A B C w b c ew eb ec hw hb hc
    f f₁ f₂ t₀ π πL πR U U₁ U₂ π₀ π₁ π₂ hU hU₁ hU₂ ε₁ ε₂ η₁ η₂
    i i' dl dr left right v₁ v₂ δ hδ proj K proj₁ K₁ proj₂ K₂ sq sq₁ sq₂ t L R θ
  obtain ⟨φ,eqφ,hφ⟩ := bigJFixed_model_eval_explicit (Y := Y) (W := Y)
    hQ Z hZ (𝟙 Y.over) g A w P μ P.theory.F ew hw q γ d hU sq
  obtain ⟨ψ,eqψ,hψ⟩ := bigJFixed_model_eval_explicit (Y := Y) (W := Y)
    hQ Z hZ (𝟙 Y.over) x B b P₁ μ₁ P₁.theory.F eb hb q a₁ e₁ hU₁ sq₁
  obtain ⟨χ,eqχ,hχ⟩ := bigJFixed_model_eval_explicit (Y := Y) (W := Y)
    hQ Z hZ (𝟙 Y.over) y C c P₂ μ₂ P₂.theory.F ec hc q a₂ e₂ hU₂ sq₂
  obtain ⟨ηL,eqL⟩ := hψ i₁ _ (pulledCurveSection_over q.left N.s N.sectionL)
    (bigJFixed_model_pulled x P₁ μ₁ q a₁ e₁ i₁ N.s N.sectionL hn.left_mark) t L
  obtain ⟨ηR,eqR⟩ := hχ i₂ _ (pulledCurveSection_over q.left N.t N.sectionR)
    (bigJFixed_model_pulled y P₂ μ₂ q a₂ e₂ i₂ N.t N.sectionR hn.right_mark) t R
  obtain ⟨l,r,δ',hδ',hl,hr,hbd⟩ := bigJFixed_binary_boundary hδ φ ψ χ
    ((dmEtaleDerivedTwoMorphism (SDM Y.scheme) hQ.1 θ).app Z)
    (eqL.trans (congrArg (fun a => ψ.hom ≫ a)
      (bigJFixed_mapValue_transport hQ.1 hU₁ (SDM Y.scheme) _ _ _ _ η₁ ηL θ Z)))
    (eqR.trans (congrArg (fun a => χ.hom ≫ a)
      (bigJFixed_mapValue_transport hQ.1 hU₂ (SDM Y.scheme) _ _ _ _ η₂ ηR θ Z)))
  obtain ⟨sl,sr⟩ := bigJFixed_cut_sections μ μ₁ μ₂ H N hn
  refine ⟨φ,ψ,χ,l,r,δ',eqφ,eqψ,eqχ,hl,hr,hbd,hδ',?_,?_⟩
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
