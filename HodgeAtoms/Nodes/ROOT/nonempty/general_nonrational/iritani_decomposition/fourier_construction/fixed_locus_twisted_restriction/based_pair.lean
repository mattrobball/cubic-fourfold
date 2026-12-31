module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_side
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_product_boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.based_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_ground
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ground_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_extension

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits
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
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
open CategoryTheory.Bicategory

open TauCeti.AlgebraicGeometry.Spaces
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β



open CategoryTheory.Pretriangulated
variable {Y : SmoothProjectiveComplexVariety}
    {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q)
    (A : RelativeDmCotangentPresentation (schemeStackMap Y.structureMap))
    {K : D[schemeStack Y.scheme]}
    (φY : K ≅ A.cotangentObject (SDM Y.scheme) (SDM base).isAlgebraicStack)
    {n₁ : ℕ} {β₁ : H₂(Y)} (P₁ : PrestableTheory Y n₁ β₁) (x : StackOver.Hom Q M(Y,n₁,β₁))
    {B₁ : D[Q.X]}
    (eb : B₁ ≅ (dmStackDerivedPullback x.left P₁.theory.hM hQ.1).obj
      ((R*(fst(P₁.p,P₁.q),P₁.theory.hM,P₁.theory.hU)).obj
        ((dmStackDerivedPullback P₁.theory.F (SDM Y.scheme) P₁.theory.hU).obj (complexDual K))))
    (v₁ : Cell(Q.X,P₁.B;x.left.vcomp P₁.p,x.left.vcomp P₁.p))
    {G₁ D₁ : D[Q.X]} (t₁ : G₁ ⟶ D₁) (l₁ : G₁ ⟶ G₁) (ψ₁ : complexDual B₁ ⟶ G₁)
    {n₂ : ℕ} {β₂ : H₂(Y)} (P₂ : PrestableTheory Y n₂ β₂) (y : StackOver.Hom Q M(Y,n₂,β₂))
    {B₂ : D[Q.X]}
    (ec : B₂ ≅ (dmStackDerivedPullback y.left P₂.theory.hM hQ.1).obj
      ((R*(fst(P₂.p,P₂.q),P₂.theory.hM,P₂.theory.hU)).obj
        ((dmStackDerivedPullback P₂.theory.F (SDM Y.scheme) P₂.theory.hU).obj (complexDual K))))
    (v₂ : Cell(Q.X,P₂.B;y.left.vcomp P₂.p,y.left.vcomp P₂.p))
    {G₂ D₂ : D[Q.X]} (t₂ : G₂ ⟶ D₂) (l₂ : G₂ ⟶ G₂) (ψ₂ : complexDual B₂ ⟶ G₂)
    {D : StackOver base} (q : StackOver.Hom Q D)
    (a₁ : StackOver.Hom D P₁.base) (a₂ : StackOver.Hom D P₂.base)
    (e₁ : Cell(Q.X,P₁.B;x.left.vcomp P₁.p,q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X,P₂.B;y.left.vcomp P₂.p,q.left.vcomp a₂.left))
    (hD : SmoothAlgebraicStackOfDimension D ((n₁ : ℤ) - 3 + ((n₂ : ℤ) - 3)))
    (R : RelativeDmCotangentPresentation q.left)
    (η : Cell(Q.X,D.X;q.left,q.left))

seal stableMapDMRealization unboundedTotalDirectImage dmStackDerivedPullback in
/-- The two tested component domains give the domain of the product
with the same relative comparisons for the loops and obstruction arrows. The absolute maps agree, and regularity
supplies an extension triangle with the prescribed boundary. -/
theorem bigJFixed_based_pair
    (H : RelativeDmCotangentPresentation Q.toBase)
    (p₁ : H.cotangentObject hQ.1 (SDM base).isAlgebraicStack ⟶ G₁)
    (m₁ : D₁ ⟶ (H.cotangentObject hQ.1 (SDM base).isAlgebraicStack)⟦(1 : ℤ)⟧)
    (p₂ : H.cotangentObject hQ.1 (SDM base).isAlgebraicStack ⟶ G₂)
    (m₂ : D₂ ⟶ (H.cotangentObject hQ.1 (SDM base).isAlgebraicStack)⟦(1 : ℤ)⟧)
    (eQ : Cell(Q.X,schemeStack base;
        (Pseudofunctor.StrongTrans.id (St Q.X)).vcomp Q.toBase,q.left.vcomp D.toBase))
    (cart : IsTwoCartesian a₁.left a₂.left P₁.base.toBase P₂.base.toBase)
    (h₁ : bigJFixed_based_model hQ A φY P₁ x eb v₁ t₁ l₁ ψ₁ H p₁ m₁)
    (h₂ : bigJFixed_based_model hQ A φY P₂ y ec v₂ t₂ l₂ ψ₂ H p₂ m₂)
    (he₁ : e₁ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) η a₁.left = v₁ ≪≫ e₁)
    (he₂ : e₂ ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) η a₂.left = v₂ ≪≫ e₂)
    (F : RelativeDmCotangentPresentation (q.left.vcomp D.toBase))
    (V : StackCotangentTransitivityForComposite q.left D.toBase hQ.1 hD.1
      (SDM base).isAlgebraicStack R F)
    (hF : F.base = schemeStackSmoothAtlas base) :
    let r := bigJFixed_loop_map (X := Q.X) (C := D.X) (D := D.X)
          (p := q.left) (q := q.left) hQ.1 hD.1 hD.1 (𝟙 _)
          ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q.left) ≪≫ η ≪≫
            (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) q.left).symm) R R
    ∃ (j : D₁ ⊞ D₂ ≅ V.pullback⟦(1 : ℤ)⟧)
      (c₁ : G₁ ⟶ R.cotangentObject hQ.1 hD.1) (c₂ : G₂ ⟶ R.cotangentObject hQ.1 hD.1),
      biprod.map t₁ t₂ ≫ j.hom = biprod.desc c₁ c₂ ≫ V.transitivity ∧
      l₁ ≫ c₁ = c₁ ≫ r ∧ l₂ ≫ c₂ = c₂ ≫ r ∧
      bigJFixed_common_arrow hQ A φY P₁ x eb q a₁ e₁ hD.1 R (ψ₁ ≫ c₁) ∧
      bigJFixed_common_arrow hQ A φY P₂ y ec q a₂ e₂ hD.1 R (ψ₂ ≫ c₂) ∧
      p₁ ≫ c₁ = bigJFixed_loop_map (X := Q.X) (C := schemeStack base) (D := D.X)
        (p := Q.toBase) (q := q.left) hQ.1 (SDM base).isAlgebraicStack hD.1 D.toBase eQ H R ∧
      ((∀ d : D₁ ⟶ D₁, ∃ z : ℤ, IsIso (𝟙 D₁ + z • d) ∧ IsIso (𝟙 D₁ + (1-z) • d)) →
        ∃ v : R.cotangentObject hQ.1 hD.1 ⟶ D₂,
          Triangle.mk c₁ v (m₂ ≫ p₁⟦(1 : ℤ)⟧') ∈ distTriang D[Q.X]) := by
  intro r
  obtain ⟨L,B,T,a,j,hB,ht,hl,hψ,o,d,hp,hm⟩ :=
    bigJFixed_based_side hQ A φY P₁ x eb v₁ t₁ l₁ ψ₁ q a₁ e₁ hD.1 R η H p₁ m₁ h₁ he₁
  obtain ⟨L',B',T',a',j',hB',ht',hl',hψ',o',d',hp',hm'⟩ :=
    bigJFixed_based_side hQ A φY P₂ y ec v₂ t₂ l₂ ψ₂ q a₂ e₂ hD.1 R η H p₂ m₂ h₂ he₂
  let g := (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) Q.toBase).symm ≪≫ eQ
  let w := (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (q.left.vcomp D.toBase)) ≪≫ g.symm ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) Q.toBase).symm
  let b := d ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) Q.toBase) ≪≫ g ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (q.left.vcomp D.toBase)).symm
  let b' := d' ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) Q.toBase) ≪≫ g ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (q.left.vcomp D.toBase)).symm
  obtain ⟨k,hk,hk'⟩ := bigJFixed_test_product_boundary hQ.1
    P₁.theory.hB_dim P₂.theory.hB_dim hD a₁ a₂ cart (x.left.vcomp P₁.p)
    (y.left.vcomp P₂.p) q.left
    ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (x.left.vcomp P₁.p)) ≪≫ e₁)
    ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (y.left.vcomp P₂.p)) ≪≫ e₂)
    L L' R (SDM base).isAlgebraicStack B B' F T T' V hB hB' hF b b'
  have split {U U' W W' A A' B B' R V : D[Q.X]}
      {t : U ⟶ A} {t' : U' ⟶ A'} {s : W ⟶ B} {s' : W' ⟶ B'}
      {j : A ≅ B} {j' : A' ≅ B'} {a : U ≅ W} {a' : U' ≅ W'}
      {k : B ⊞ B' ≅ V} {v : R ⟶ V} {c : W ⟶ R} {c' : W' ⟶ R}
      (ht : t ≫ j.hom = a.hom ≫ s) (ht' : t' ≫ j'.hom = a'.hom ≫ s')
      (hk : biprod.map s s' ≫ k.hom = biprod.desc c c' ≫ v) :
      biprod.map t t' ≫ (biprod.mapIso j j' ≪≫ k).hom =
        biprod.desc (a.hom ≫ c) (a'.hom ≫ c') ≫ v := by
    have p := biprod.inl ≫= hk
    have p' := biprod.inr ≫= hk
    rw [biprod.inl_map_assoc, biprod.inl_desc_assoc] at p
    rw [biprod.inr_map_assoc, biprod.inr_desc_assoc] at p'
    change biprod.map t t' ≫ biprod.map j.hom j'.hom ≫ k.hom = _
    apply biprod.hom_ext'
    · rw [biprod.inl_map_assoc, biprod.inl_map_assoc, biprod.inl_desc_assoc,
        reassoc_of% ht,p,Category.assoc]
    · rw [biprod.inr_map_assoc, biprod.inr_map_assoc, biprod.inr_desc_assoc,
        reassoc_of% ht',p',Category.assoc]
  have ht₀ := split ht ht' hk
  have hq := bigJFixed_loop_ground hQ.1 (SDM base).isAlgebraicStack P₁.theory.hB hD.1
    o ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (x.left.vcomp P₁.p)) ≪≫ e₁) eQ (eqToIso (Over.w a₁)) H L R
  erw [← hp,Category.assoc] at hq
  refine ⟨_,_,_,ht₀,hl,hl',hψ,hψ',hq,?_⟩
  intro reg
  have ha := bigJFixed_based_triangle hQ A φY P₁ x eb v₁ t₁ l₁ ψ₁ H p₁ m₁ h₁
  have hb := bigJFixed_ground_triangle hQ.1 (SDM base).isAlgebraicStack hD.1 H V eQ w
  refine bigJFixed_product_extension ha hb (biprod.mapIso j j' ≪≫ k) _ hq ?_ ?_ reg
  · have hh := biprod.inl ≫= ht₀
    erw [biprod.inl_map_assoc,biprod.inl_desc_assoc] at hh
    exact hh
  · have h₀ := bigJFixed_loop_ground hQ.1 (SDM base).isAlgebraicStack
      (SDM base).isAlgebraicStack (SDM base).isAlgebraicStack b w d (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (𝟙 (St (schemeStack base)))) B F H
    have h₀' := bigJFixed_loop_ground hQ.1 (SDM base).isAlgebraicStack
      (SDM base).isAlgebraicStack (SDM base).isAlgebraicStack b' w d' (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (𝟙 (St (schemeStack base)))) B' F H
    have paste {X Y Z U W U' W' N L : D[Q.X]}
        {a : U ≅ W} {a' : U' ≅ W'} {k : W ⊞ W' ≅ N}
        {r : N ⟶ Z⟦(1 : ℤ)⟧} {s : W ⟶ X⟦(1 : ℤ)⟧} {s' : W' ⟶ Y⟦(1 : ℤ)⟧}
        {b : X ⟶ Z} {b' : Y ⟶ Z} {d : X ⟶ L} {d' : Y ⟶ L} {w : Z ⟶ L}
        (hk : k.hom ≫ r = biprod.desc (s ≫ b⟦(1 : ℤ)⟧') (s' ≫ b'⟦(1 : ℤ)⟧'))
        (hb : b ≫ w = d) (hb' : b' ≫ w = d') :
        (biprod.mapIso a a' ≪≫ k).hom ≫ r ≫ w⟦(1 : ℤ)⟧' =
          biprod.desc (a.hom ≫ s ≫ d⟦(1 : ℤ)⟧') (a'.hom ≫ s' ≫ d'⟦(1 : ℤ)⟧') := by
      change (biprod.map a.hom a'.hom ≫ k.hom) ≫ _ = _
      rw [Category.assoc, reassoc_of% hk]
      apply biprod.hom_ext'
      · rw [biprod.inl_map_assoc, biprod.inl_desc_assoc, biprod.inl_desc,
          Category.assoc, ← Functor.map_comp, hb]
      · rw [biprod.inr_map_assoc, biprod.inr_desc_assoc, biprod.inr_desc,
          Category.assoc, ← Functor.map_comp, hb']
    rw [hm,hm']
    exact paste hk' h₀ h₀'
end HodgeAtoms.Stack
