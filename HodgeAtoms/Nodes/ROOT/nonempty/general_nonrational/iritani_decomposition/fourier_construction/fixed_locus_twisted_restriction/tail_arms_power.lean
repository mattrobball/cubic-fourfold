module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.class_centre_mark
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.power_node_retract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_marks.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tail_arms
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_side_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] Abelian.hasFiniteBiproducts Limits.hasBinaryBiproducts_of_finite_biproducts

open CategoryTheory.Limits Opposite MarkedCurveSections
open scoped ZeroObject
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "base" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))



local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm base).isAlgebraicStack
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i
local notation "pull(" f "," hX "," hY ")" => dmStackDerivedPullback f hX hY
local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "tg(" Y "," hQ "," Z "," t ")" =>
  (dmStackDerivedPullback t (SDM (SmoothProjectiveComplexVariety.scheme Y)) (And.left hQ)).obj Z

variable {n : ℕ} {Bk : Fin (n+1) → StackInGroupoids.{0}} (hBk : ∀ k, IsDeligneMumford (Bk k))
    {Fv : SmoothProjectiveComplexVariety} (PF : RelativeDmCotangentPresentation (sm Fv.over.hom))
    {X : ∀ k, D[Bk k]} (ends : ∀ k, St (Bk k) ⟶ rep Fv.over.left)
    (a : ∀ k, X k ⟶ (dmStackDerivedPullback (ends k) (dm Fv.over.left) (hBk k)).obj
      (complexDual (PF.cotangentObject (dm Fv.over.left) bas)))
    {P B : StackInGroupoids.{0}} (hP : IsDeligneMumford P) (hB : IsDeligneMumford B)
    (r₀ : St P ⟶ St (Bk (Fin.last n))) (r : ∀ j : Fin n, St P ⟶ St (Bk j.castSucc))
    (t : St P ⟶ rep (schemePower Fv.over (n + 1)).left)
    (ε₀ : r₀ ≫ ends (Fin.last n) ≅ t ≫ sm pr(Fv.over,n + 1,Fin.last n))
    (εr : ∀ j : Fin n, r j ≫ ends j.castSucc ≅ t ≫ sm pr(Fv.over,n + 1,j.castSucc))
    (g : St B ⟶ St P) (u : St B ⟶ rep (schemePower Fv.over (n+1)).left)
    (η₁ : ∀ j : Fin (n+1), Cell(B,schemeStack Fv.over.left; g.vcomp (t.vcomp (sm pr(Fv.over,n+1,j))),
      u.vcomp (sm pr(Fv.over,n+1,j))))

/-- The seed and the arms of the ordered part as one family, in the coordinates of the power. Let
stacks `Bk k` with complexes `X k`, end maps to the fixed target and values `a k` at the ends be
given for the `n+1` coordinates, with a map from `P` to the last one (the seed) and maps to the
others (the arms), compatible with the coordinates of a map `t` from `P` to the power. Then there
are one family `Z` on `P` with isomorphisms to the pulled back complexes and values `w` at the
coordinates that are the pulled back values. On a test stack with squares for the seed and for
every arm, there are isomorphisms out of the pullbacks of all `Z j` with the same squares. -/
theorem bigJFixed_tail_arms_power :
    ∃ (Z : Fin (n+1) → D[P])
      (z₀ : Z (Fin.last n) ≅ (dmStackDerivedPullback r₀ (hBk (Fin.last n)) hP).obj (X (Fin.last n)))
      (z : ∀ j : Fin n, Z j.castSucc ≅
        (dmStackDerivedPullback (r j) (hBk j.castSucc) hP).obj (X j.castSucc))
      (w : ∀ j : Fin (n+1), Z j ⟶
        (dmStackDerivedPullback (t ≫ sm pr(Fv.over,n+1,j)) (dm Fv.over.left) hP).obj
          (complexDual (PF.cotangentObject (dm Fv.over.left) bas))),
      w (Fin.last n) = z₀.hom ≫ (dmStackDerivedPullback r₀ (hBk (Fin.last n)) hP).map (a (Fin.last n)) ≫
          ((dmDerivedPullbackCompIso (ends (Fin.last n)) r₀ (dm Fv.over.left) (hBk (Fin.last n)) hP).symm ≪≫
            dmEtaleDerivedTwoMorphism (dm Fv.over.left) hP ε₀).hom.app
              (complexDual (PF.cotangentObject (dm Fv.over.left) bas)) ∧
      (∀ j : Fin n, w j.castSucc = (z j).hom ≫ (dmStackDerivedPullback (r j) (hBk j.castSucc) hP).map (a j.castSucc) ≫
          ((dmDerivedPullbackCompIso (ends j.castSucc) (r j) (dm Fv.over.left) (hBk j.castSucc) hP).symm ≪≫
            dmEtaleDerivedTwoMorphism (dm Fv.over.left) hP (εr j)).hom.app
              (complexDual (PF.cotangentObject (dm Fv.over.left) bas))) ∧
      ∀ {Fs : Fin (n+1) → D[B]}
        (S : ∀ j, Fs j ⟶ (dmStackDerivedPullback u (dm (schemePower Fv.over (n+1)).left) hB).obj
          ((dmStackDerivedPullback (sm pr(Fv.over,n+1,j)) (dm Fv.over.left)
            (dm (schemePower Fv.over (n+1)).left)).obj (complexDual (PF.cotangentObject (dm Fv.over.left) bas))))
        (ρ₀ : (pull(g,hP,hB)).obj ((dmStackDerivedPullback r₀ (hBk (Fin.last n)) hP).obj
          (X (Fin.last n))) ≅ Fs (Fin.last n))
        (ρ : ∀ j : Fin n, (pull(g,hP,hB)).obj
          ((dmStackDerivedPullback (r j) (hBk j.castSucc) hP).obj (X j.castSucc)) ≅ Fs j.castSucc),
        (pull(g,hP,hB)).map ((dmStackDerivedPullback r₀ (hBk (Fin.last n)) hP).map (a (Fin.last n)) ≫
          ((dmDerivedPullbackCompIso (ends (Fin.last n)) r₀ (dm Fv.over.left) (hBk (Fin.last n)) hP).symm ≪≫
            dmEtaleDerivedTwoMorphism (dm Fv.over.left) hP ε₀).hom.app
              (complexDual (PF.cotangentObject (dm Fv.over.left) bas))) ≫
          (dmEtaleDerivedTriangleComparison (t.vcomp (sm pr(Fv.over,n+1,Fin.last n))) g (u.vcomp (sm pr(Fv.over,n+1,Fin.last n)))
            (η₁ (Fin.last n)) hP (dm Fv.over.left) hB).hom.app _ ≫
          (dmDerivedPullbackCompIso (sm pr(Fv.over,n+1,Fin.last n)) u (dm Fv.over.left)
            (dm (schemePower Fv.over (n + 1)).left) hB).hom.app _ = ρ₀.hom ≫ S (Fin.last n) →
        (∀ j : Fin n, (pull(g,hP,hB)).map ((dmStackDerivedPullback (r j) (hBk j.castSucc) hP).map (a j.castSucc) ≫
          ((dmDerivedPullbackCompIso (ends j.castSucc) (r j) (dm Fv.over.left) (hBk j.castSucc) hP).symm ≪≫
            dmEtaleDerivedTwoMorphism (dm Fv.over.left) hP (εr j)).hom.app
              (complexDual (PF.cotangentObject (dm Fv.over.left) bas))) ≫
          (dmEtaleDerivedTriangleComparison (t.vcomp (sm pr(Fv.over,n+1,j.castSucc))) g (u.vcomp (sm pr(Fv.over,n+1,j.castSucc)))
            (η₁ (j.castSucc)) hP (dm Fv.over.left) hB).hom.app _ ≫
          (dmDerivedPullbackCompIso (sm pr(Fv.over,n+1,j.castSucc)) u (dm Fv.over.left)
            (dm (schemePower Fv.over (n + 1)).left) hB).hom.app _ = (ρ j).hom ≫ S j.castSucc) →
        ∃ ra : ∀ j : Fin (n+1), (pull(g,hP,hB)).obj (Z j) ≅ Fs j,
          ∀ j, (pull(g,hP,hB)).map (w j) ≫
          (dmEtaleDerivedTriangleComparison (t.vcomp (sm pr(Fv.over,n+1,j))) g (u.vcomp (sm pr(Fv.over,n+1,j)))
            (η₁ j) hP (dm Fv.over.left) hB).hom.app _ ≫
          (dmDerivedPullbackCompIso (sm pr(Fv.over,n+1,j)) u (dm Fv.over.left)
            (dm (schemePower Fv.over (n + 1)).left) hB).hom.app _ = (ra j).hom ≫ S j := by
  obtain ⟨Z,z₀,z,w,hwl,hwc,H⟩ := bigJFixed_tail_arms (pull(g,hP,hB))
    (W := fun j : Fin (n+1) => (dmStackDerivedPullback (t ≫ sm pr(Fv.over,n+1,j)) (dm Fv.over.left)
      hP).obj (complexDual (PF.cotangentObject (dm Fv.over.left) bas)))
    ((dmStackDerivedPullback r₀ (hBk (Fin.last n)) hP).map (a (Fin.last n)) ≫
          ((dmDerivedPullbackCompIso (ends (Fin.last n)) r₀ (dm Fv.over.left) (hBk (Fin.last n)) hP).symm ≪≫
            dmEtaleDerivedTwoMorphism (dm Fv.over.left) hP ε₀).hom.app
              (complexDual (PF.cotangentObject (dm Fv.over.left) bas)))
    (fun j => (dmStackDerivedPullback (r j) (hBk j.castSucc) hP).map (a j.castSucc) ≫
          ((dmDerivedPullbackCompIso (ends j.castSucc) (r j) (dm Fv.over.left) (hBk j.castSucc) hP).symm ≪≫
            dmEtaleDerivedTwoMorphism (dm Fv.over.left) hP (εr j)).hom.app
              (complexDual (PF.cotangentObject (dm Fv.over.left) bas)))
  exact ⟨Z,z₀,z,w,hwl,hwc,fun S ρ₀ ρ e₀ e => H (fun j => (dmEtaleDerivedTriangleComparison (t.vcomp (sm pr(Fv.over,n+1,j))) g (u.vcomp (sm pr(Fv.over,n+1,j)))
            (η₁ j) hP (dm Fv.over.left) hB).hom.app _ ≫
          (dmDerivedPullbackCompIso (sm pr(Fv.over,n+1,j)) u (dm Fv.over.left)
            (dm (schemePower Fv.over (n + 1)).left) hB).hom.app _) S ρ₀ ρ e₀ e⟩

end HodgeAtoms.Stack
