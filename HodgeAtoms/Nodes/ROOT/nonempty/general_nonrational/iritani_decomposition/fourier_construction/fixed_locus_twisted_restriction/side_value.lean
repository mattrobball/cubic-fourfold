module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.value_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_value_pull
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] _root_.Child1
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pull(" f "," hX "," hY ")" => dmStackDerivedPullback f hX hY

private theorem sideChain {C E : Type*} [Category* C] [Category* E] (L : C ⥤ E)
    {A B Q : C} {z : A ⟶ B} {m : B ⟶ Q} {X X' X₁ X₂ X₃ X₄ X₅ X₆ : E} {t : L.obj Q ⟶ X}
    {c : X ⟶ X'} {T : L.obj B ⟶ X₁} {a : X₁ ⟶ X₂} {s s' : X₂ ⟶ X} {ρ : X₁ ⟶ X₃} {u : X₃ ⟶ X₄}
    {k : X₄ ⟶ X₅} {m' : X₅ ⟶ X} {c' : X₅ ⟶ X₆} {n : X₆ ⟶ X'}
    (h₁ : L.map m ≫ t = T ≫ a ≫ s) (hs : s = s') (h₂ : a ≫ s' = ρ ≫ u ≫ k ≫ m')
    (h₃ : m' ≫ c = c' ≫ n) :
    L.map (z ≫ m) ≫ t ≫ c = (L.map z ≫ T) ≫ ρ ≫ (u ≫ k ≫ c') ≫ n := by
  subst hs
  rw [L.map_comp, Category.assoc, ← Category.assoc (L.map m), h₁, h₂]
  simp only [Category.assoc, h₃]

/-- The value at a mark of a pulled back side of the product. The side `U` has
sections `B` split off from `A`, with a value `v` in the ambient target `Y`,
restricted to the fixed target `T` by `r`. Pulled back along `y` to the product
and then along `g` to the ordered part, its value at the mark is the split
section followed by the value `u` on the ordered part, restricted by `r` in the
coordinate `pr` of the power. -/
theorem bigJFixed_side_value {V F : Scheme.{0}} {U P M Z : StackInGroupoids.{0}}
    (hY : IsDeligneMumford (schemeStack V)) (hT : IsDeligneMumford (schemeStack F))
    (hU : IsDeligneMumford U) (hP : IsDeligneMumford P) (hM : IsDeligneMumford M)
    (hZ : IsDeligneMumford Z)
    (p : StackInGroupoids.Hom (schemeStack F) (schemeStack V))
    (ev : StackInGroupoids.Hom U (schemeStack F)) (y : StackInGroupoids.Hom P U)
    (g : StackInGroupoids.Hom M P) (yB : StackInGroupoids.Hom M U)
    (q : StackInGroupoids.Hom P (schemeStack F))
    (pr : StackInGroupoids.Hom Z (schemeStack F)) (uB : StackInGroupoids.Hom M Z)
    (h : Cell(M,U;g.vcomp y,yB)) (ε : Cell(P,schemeStack F;y.vcomp ev,q))
    (η : Cell(M,schemeStack F;g.vcomp q,uB.vcomp pr))
    (δ : Cell(M,schemeStack F;yB.vcomp ev,uB.vcomp pr))
    (ηY : Cell(M,schemeStack V;yB.vcomp (ev.vcomp p),(uB.vcomp pr).vcomp p))
    (K : D[schemeStack V]) {N : D[schemeStack F]} (r : (pull(p,hY,hT)).obj K ⟶ N)
    {A B : D[U]} {C : D[M]} (R : Retract B A) (e : (pull(yB,hU,hM)).obj A ≅ C)
    (v : A ⟶ (pull((ev.vcomp p),hY,hU)).obj K)
    (u : C ⟶ (pull(((uB.vcomp pr).vcomp p),hY,hM)).obj K)
    (hv : (pull(yB,hU,hM)).map v ≫ (dmEtaleDerivedTriangleComparison (ev.vcomp p) yB
      ((uB.vcomp pr).vcomp p) ηY hU hY hM).hom.app K = e.hom ≫ u)
    {Z₀ : D[P]} (z : Z₀ ≅ (pull(y,hU,hP)).obj B) :
    let a := R.i ≫ v ≫ (dmDerivedPullbackCompIso p ev hY hT hU).hom.app K ≫
      (pull(ev,hT,hU)).map r
    (pull(g,hP,hM)).map (z.hom ≫ (pull(y,hU,hP)).map a ≫
        ((dmDerivedPullbackCompIso ev y hT hU hP).symm ≪≫
          dmEtaleDerivedTwoMorphism hT hP ε).hom.app N) ≫
      (dmEtaleDerivedTriangleComparison q g (uB.vcomp pr) η hP hT hM).hom.app N ≫
      (dmDerivedPullbackCompIso pr uB hT hZ hM).hom.app N =
    ((pull(g,hP,hM)).mapIso z ≪≫
        (dmEtaleDerivedTriangleComparison y g yB h hP hU hM).app B).hom ≫
      ((R.map (pull(yB,hU,hM))).trans e.retract).i ≫
      (u ≫ (dmDerivedPullbackCompIso p (uB.vcomp pr) hY hT hM).hom.app K ≫
        (dmDerivedPullbackCompIso pr uB hT hZ hM).hom.app ((pull(p,hY,hT)).obj K)) ≫
      (pull(uB,hZ,hM)).map ((pull(pr,hT,hZ)).map r) := by
  intro a
  have h₁ := bigJFixed_value_paste hT hU hP hM ev y g yB q (uB.vcomp pr) h ε η δ N a
  have h₂ := bigJFixed_fixed_value_pull hY hT hU hM p ev yB (uB.vcomp pr) δ ηY K r R e v u hv
  have h₃ := (dmDerivedPullbackCompIso pr uB hT hZ hM).hom.naturality r
  have hs : ((dmDerivedPullbackCompIso ev yB hT hU hM).symm ≪≫
        dmEtaleDerivedTwoMorphism hT hM δ).hom.app N =
      (dmEtaleDerivedTriangleComparison ev yB (uB.vcomp pr) δ hU hT hM).hom.app N := by
    rw [dmEtaleDerivedTriangleComparison_eq]
    simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2]
  exact sideChain (pull(g,hP,hM)) h₁ hs h₂ h₃
end HodgeAtoms.Stack
