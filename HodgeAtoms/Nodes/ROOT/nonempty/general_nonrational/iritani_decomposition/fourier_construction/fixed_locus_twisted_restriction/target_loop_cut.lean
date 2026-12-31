module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_action_cell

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

local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "snd(" p "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
local notation "I(" A ")" => Pseudofunctor.StrongTrans.id (StackInGroupoids.toSchPseudofunctor A)

/-- One target action induces all five squares of the cut triangle.
Only the group lifts on the two pieces and at their attaching sections
need to be compared. The lift on the composite section follows. -/
theorem bigJFixed_target_loop_cut {S D C A B : StackInGroupoids.{0}} {Y : Scheme.{0}}
    {π : StackInGroupoids.Hom C D} {πL : StackInGroupoids.Hom A D} {πR : StackInGroupoids.Hom B D}
    (q : StackInGroupoids.Hom S D) (N : OneNodeFamily π πL πR) (hS : IsDeligneMumford S) :
    let U := twoFibreProductStack q π
    let L := twoFibreProductStack q πL
    let V := twoFibreProductStack q πR
    let π₀ : StackInGroupoids.Hom U S := fst(q,π)
    let π₁ : StackInGroupoids.Hom L S := fst(q,πL)
    let π₂ : StackInGroupoids.Hom V S := fst(q,πR)
    let r := pulledCurvePiece q N.l N.overL
    let r' := pulledCurvePiece q N.r N.overR
    let z := pulledCurveSection q N.s N.sectionL
    let z' := pulledCurveSection q N.t N.sectionR
    let hY := algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj Y)
    ∀ (hU : IsDeligneMumford U) (hL : IsDeligneMumford L) (hV : IsDeligneMumford V)
      (Z : D[schemeStack Y]) (f : StackInGroupoids.Hom U (schemeStack Y))
      (f₁ : StackInGroupoids.Hom L (schemeStack Y)) (f₂ : StackInGroupoids.Hom V (schemeStack Y))
      (t : StackInGroupoids.Hom S (schemeStack Y))
      (εL : Cell(L,schemeStack Y; r.vcomp f,f₁)) (εR : Cell(V,schemeStack Y; r'.vcomp f,f₂))
      (ηL : Cell(S,schemeStack Y; z.vcomp f₁,t)) (ηR : Cell(S,schemeStack Y; z'.vcomp f₂,t))
      (δ : (dmStackDerivedPullback t hY hS).obj Z ⟶
        ((R*(π₀,hS,hU)).obj ((dmStackDerivedPullback f hY hU).obj Z))⟦(1 : ℤ)⟧),
    let η := Bicategory.associator (B := SchPseudofunctor.{0}) z r f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) z εL ≪≫ ηL
    (∀ (k₀ : StackInGroupoids.Hom U U) (c₀ : Cell(U,S; π₀,k₀.vcomp π₀))
        (n : Cell(S,U; z.vcomp r,(z.vcomp r).vcomp k₀)),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) n π₀ ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) (z.vcomp r) k₀ π₀ =
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (z.vcomp r) c₀ →
      ∀ (kL : StackInGroupoids.Hom L L) (kR : StackInGroupoids.Hom V V)
        (_ : Cell(L,U; r.vcomp k₀,kL.vcomp r)) (_ : Cell(V,U; r'.vcomp k₀,kR.vcomp r'))
        {G₀ : StackInGroupoids.Hom U (schemeStack Y)} (ε : Cell(U,schemeStack Y; k₀.vcomp f,G₀))
        (χ : (dmStackDerivedPullback G₀ hY hU).obj Z ⟶ (dmStackDerivedPullback f hY hU).obj Z)
        (b : (dmStackDerivedPullback t hY hS).obj Z ⟶ (dmStackDerivedPullback t hY hS).obj Z),
      bigJFixed_section_coefficient hU hS hY f k₀ ε (z.vcomp r) n
        η Z χ b →
        δ ≫ (mapRestriction hS hU hU hY π₀ f k₀ c₀ ε Z ≫ (R*(π₀,hS,hU)).map χ)⟦(1 : ℤ)⟧' =
          b ≫ δ) →
    ∀ (e : Cell(S,D; I(S).vcomp q,q)),
    let k := pulledCurveBaseMap π I(S) e
    let k₁ := pulledCurveBaseMap πL I(S) e
    let k₂ := pulledCurveBaseMap πR I(S) e
    let c := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) π₀).symm ≪≫ (pulledCurveBaseMap_over π I(S) e).symm
    let c₁ := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) π₁).symm ≪≫ (pulledCurveBaseMap_over πL I(S) e).symm
    let c₂ := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) π₂).symm ≪≫ (pulledCurveBaseMap_over πR I(S) e).symm
    ∀ {G : StackInGroupoids.Hom U (schemeStack Y)} {G₁ : StackInGroupoids.Hom L (schemeStack Y)}
      {G₂ : StackInGroupoids.Hom V (schemeStack Y)}
      (ε : Cell(U,schemeStack Y; k.vcomp f,G)) (ε₁ : Cell(L,schemeStack Y; k₁.vcomp f₁,G₁))
      (ε₂ : Cell(V,schemeStack Y; k₂.vcomp f₂,G₂))
      (χ : (dmStackDerivedPullback G hY hU).obj Z ⟶ (dmStackDerivedPullback f hY hU).obj Z)
      (χ₁ : (dmStackDerivedPullback G₁ hY hL).obj Z ⟶ (dmStackDerivedPullback f₁ hY hL).obj Z)
      (χ₂ : (dmStackDerivedPullback G₂ hY hV).obj Z ⟶ (dmStackDerivedPullback f₂ hY hV).obj Z)
      (b : (dmStackDerivedPullback t hY hS).obj Z ⟶ (dmStackDerivedPullback t hY hS).obj Z)
      {T : StackInGroupoids.{0}} (hT : IsDeligneMumford T)
      (p a : StackInGroupoids.Hom T (schemeStack Y))
      (α : (dmStackDerivedPullback a hY hT).obj Z ⟶ (dmStackDerivedPullback p hY hT).obj Z)
      (i : StackInGroupoids.Hom U T) (i₁ : StackInGroupoids.Hom L T)
      (i₂ : StackInGroupoids.Hom V T) (j : StackInGroupoids.Hom S T)
      (u : Cell(U,schemeStack Y;i.vcomp p,f)) (v : Cell(U,schemeStack Y;i.vcomp a,G))
      (u₁ : Cell(L,schemeStack Y;i₁.vcomp p,f₁)) (v₁ : Cell(L,schemeStack Y;i₁.vcomp a,G₁))
      (u₂ : Cell(V,schemeStack Y;i₂.vcomp p,f₂)) (v₂ : Cell(V,schemeStack Y;i₂.vcomp a,G₂))
      (s : Cell(S,schemeStack Y;j.vcomp p,t)) (w : Cell(S,schemeStack Y;j.vcomp a,t))
      (_d₁ : Cell(L,T;i₁,r.vcomp i)) (_d₂ : Cell(V,T;i₂,r'.vcomp i))
      (_n₁ : Cell(S,T;j,z.vcomp i₁)) (_n₂ : Cell(S,T;j,z'.vcomp i₂)),
    bigJFixed_target_coefficient hY hT hU p a i u v Z α χ →
    bigJFixed_target_coefficient hY hT hL p a i₁ u₁ v₁ Z α χ₁ →
    bigJFixed_target_coefficient hY hT hV p a i₂ u₂ v₂ Z α χ₂ →
    bigJFixed_target_coefficient hY hT hS p a j s w Z α b →
    bigJFixed_cut_squares
      (mapRestriction hS hU hL hY π₀ f r (pulledCurvePiece_over q N.l N.overL) εL Z)
      (mapRestriction hS hU hV hY π₀ f r' (pulledCurvePiece_over q N.r N.overR) εR Z)
      (mapValue hS hL hY π₁ f₁ z (pulledCurveSection_over q N.s N.sectionL) ηL Z)
      (mapValue hS hV hY π₂ f₂ z' (pulledCurveSection_over q N.t N.sectionR) ηR Z) δ
      (mapRestriction hS hU hU hY π₀ f k c ε Z ≫ (R*(π₀,hS,hU)).map χ)
      (mapRestriction hS hL hL hY π₁ f₁ k₁ c₁ ε₁ Z ≫ (R*(π₁,hS,hL)).map χ₁)
      (mapRestriction hS hV hV hY π₂ f₂ k₂ c₂ ε₂ Z ≫ (R*(π₂,hS,hV)).map χ₂) b := by
  intro U L V π₀ π₁ π₂ r r' z z' hY hU hL hV Z f f₁ f₂ t εL εR ηL ηR δ η hact
    e k k₁ k₂ c c₁ c₂ G G₁ G₂ ε ε₁ ε₂ χ χ₁ χ₂ b T hT p a α i i₁ i₂ j u v u₁ v₁ u₂ v₂
    s w d₁ d₂ n₁ n₂ hx hx₁ hx₂ hb
  let n := n₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) z d₁ ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) z r i).symm
  obtain ⟨θL,h₁⟩ := bigJFixed_target_action_cell hY hT hU p a i u v Z α χ hx
    hL r i₁ d₁ u₁ v₁ χ₁ hx₁ εL
  obtain ⟨θR,h₂⟩ := bigJFixed_target_action_cell hY hT hU p a i u v Z α χ hx
    hV r' i₂ d₂ u₂ v₂ χ₂ hx₂ εR
  obtain ⟨τL,hb₁⟩ := bigJFixed_target_action_cell hY hT hL p a i₁ u₁ v₁ Z α χ₁ hx₁
    hS z j n₁ s w b hb ηL
  obtain ⟨τR,hb₂⟩ := bigJFixed_target_action_cell hY hT hV p a i₂ u₂ v₂ Z α χ₂ hx₂
    hS z' j n₂ s w b hb ηR
  obtain ⟨τ,hb₀⟩ := bigJFixed_target_action_cell hY hT hU p a i u v Z α χ hx
    hS (z.vcomp r) j n s w b hb η
  exact bigJFixed_loop_cut (Y := Y) q N hS hU hL hV Z f f₁ f₂ t εL εR ηL ηR δ hact
    e ε ε₁ ε₂ θL θR τL τR τ χ χ₁ χ₂ b h₁ h₂ hb₁ hb₂ hb₀

end HodgeAtoms.Stack
