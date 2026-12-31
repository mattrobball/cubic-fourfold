module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tail_arms_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_power_coordinate
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
open CategoryTheory.Limits Opposite MarkedCurveSections
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "base" => Spec (CommRingCat.of ℂ)

local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "rep" X:max => St (schemeStack X)
local notation "sm" f:max => schemeStackMap f
local notation "dm" Y:max => schemeStack_isDeligneMumford Y
local notation "bas" => (dm base).isAlgebraicStack
local notation "pr(" Y "," n "," i ")" => WidePullback.π (fun _ : Fin n => Over.hom Y) i
local notation "pull(" f "," hX "," hY ")" => dmStackDerivedPullback f hX hY

variable {n : ℕ} {Bk : Fin (n+1) → StackOver base} (hBk : ∀ k, IsDeligneMumford (Bk k).toOver.left)
    {Fv : SmoothProjectiveComplexVariety} (PF : RelativeDmCotangentPresentation (sm Fv.over.hom))
    {X : ∀ k, D[(Bk k).toOver.left]} (ends : ∀ k, St (Bk k).toOver.left ⟶ rep Fv.over.left)
    (a : ∀ k, X k ⟶ (dmStackDerivedPullback (ends k) (dm Fv.over.left) (hBk k)).obj
      (complexDual (PF.cotangentObject (dm Fv.over.left) bas)))
    {P : StackInGroupoids.{0}} {B A : StackOver base} (hP : IsDeligneMumford P) (hB : IsDeligneMumford B.X)
    (pr₀ : StackOver.Hom A (Bk (Fin.last n))) (prA : ∀ j : Fin n, StackOver.Hom A (Bk j.castSucc))
    (x : St P ⟶ St A.toOver.left)
    (t : St P ⟶ rep (schemePower Fv.over (n + 1)).left)
    (ε₀ : (x ≫ pr₀.left) ≫ ends (Fin.last n) ≅ t ≫ sm pr(Fv.over,n + 1,Fin.last n))
    (εr : ∀ j : Fin n, (x ≫ (prA j).left) ≫ ends j.castSucc ≅ t ≫ sm pr(Fv.over,n + 1,j.castSucc))
    (g : St B.X ⟶ St P) (u : St B.X ⟶ rep (schemePower Fv.over (n+1)).left)
    (η₁ : ∀ j : Fin (n+1), Cell(B.X,schemeStack Fv.over.left; g.vcomp (t.vcomp (sm pr(Fv.over,n+1,j))),
      u.vcomp (sm pr(Fv.over,n+1,j))))

    {Yv : SmoothProjectiveComplexVariety} (i : Fv.over ⟶ Yv.over) (K : D[schemeStack Yv.over.left])
    (Rt : Retract (complexDual (PF.cotangentObject (dm Fv.over.left) bas))
      (pull(sm i.left,dm Yv.over.left,dm Fv.over.left).obj K))
    (J : schemePower Fv.over (n+1) ⟶ schemePower Yv.over (n+1))
    (hk : ∀ j : Fin (n+1), (sm pr(Fv.over,n+1,j) ≫ sm i.left :
      rep (schemePower Fv.over (n+1)).left ⟶ rep Yv.over.left) = sm J.left ≫ sm pr(Yv.over,n+1,j))
    (wa : ∀ j, StackOver.Hom B (Bk j))
    (s : Fin (n+1) → (St B.X ⟶ rep Yv.over.left))
    {BA Fs : Fin (n+1) → D[B.X]}
    (bA : ∀ j (t' : St B.X ⟶ rep Yv.over.left), (s j ≅ t') →
      (BA j ⟶ pull(t',dm Yv.over.left,hB).obj K))
    (Ps : ∀ j, Retract (Fs j) (BA j))

local notation "KF" => complexDual (PF.cotangentObject (dm Fv.over.left) bas)
local notation "cwAt(" j ")" =>
    ((dmDerivedPullbackCompIso (sm pr(Yv.over,n+1,j)) (u ≫ sm J.left) (dm Yv.over.left)
        (dm (schemePower Yv.over (n+1)).left) hB).app K ≪≫
      (dmDerivedPullbackCompIso (sm J.left) u (dm (schemePower Yv.over (n+1)).left)
        (dm (schemePower Fv.over (n+1)).left) hB).app
          (pull(sm pr(Yv.over,n+1,j),dm Yv.over.left,dm (schemePower Yv.over (n+1)).left).obj K) ≪≫
      (pull(u,dm (schemePower Fv.over (n+1)).left,hB).mapIso
        (((dmDerivedPullbackCompIso (sm i.left) (sm pr(Fv.over,n+1,j)) (dm Yv.over.left) (dm Fv.over.left)
          (dm (schemePower Fv.over (n+1)).left)).app K).symm ≪≫
        eqToIso (congrArg (fun c : rep (schemePower Fv.over (n+1)).left ⟶ rep Yv.over.left =>
          pull(c,dm Yv.over.left,dm (schemePower Fv.over (n+1)).left).obj K) (hk j)) ≪≫
        (dmDerivedPullbackCompIso (sm pr(Yv.over,n+1,j)) (sm J.left) (dm Yv.over.left)
          (dm (schemePower Yv.over (n+1)).left) (dm (schemePower Fv.over (n+1)).left)).app K)).symm).hom

local notation "nodeRet(" j ")" =>
  ((Rt.map pull(sm pr(Fv.over,n+1,j),dm Fv.over.left,dm (schemePower Fv.over (n+1)).left)).map
    pull(u,dm (schemePower Fv.over (n+1)).left,hB))

/-- Assemble the marked evaluation squares in the order of the arms, including the seed.
After change of coordinates through the power map, the comparisons use the same
twice pulled back node retract at every coordinate. -/
theorem bigJFixed_class_arm_squares
    (cA : ∀ j, Nonempty Cell(B.X,(Bk j).toOver.left;g.vcomp (x.vcomp
      (Fin.lastCases (motive := fun k => StackOver.Hom A (Bk k)) pr₀ prA j).left), (wa j).left))
    (R : ∀ j, s j ≅ (u ≫ sm J.left) ≫ sm pr(Yv.over,n+1,j))
    (nat : ∀ j (t' t : St B.X ⟶ rep Yv.over.left) (e : s j ≅ t') (c : t' ≅ t),
      bA j t (e ≪≫ c) = bA j t' e ≫ (dmEtaleDerivedTwoMorphism (dm Yv.over.left) hB c).hom.app K)
    (square : ∀ j, ∀ {U C : StackInGroupoids.{0}} (hU : IsDeligneMumford U) (hC : IsDeligneMumford C)
      (b : StackInGroupoids.Hom U (Bk j).toOver.left) (h : StackInGroupoids.Hom B.X U)
      (q : StackInGroupoids.Hom U (schemeStack Fv.over.left))
      (pr : StackInGroupoids.Hom C (schemeStack Fv.over.left)) (uB : StackInGroupoids.Hom B.X C)
      (_c₁ : Cell(B.X,(Bk j).toOver.left; h.vcomp b,(wa j).left))
      (ε₁ : Cell(U,schemeStack Fv.over.left; b.vcomp (ends j),q))
      (η₁ : Cell(B.X,schemeStack Fv.over.left; h.vcomp q,uB.vcomp pr))
      (ζ' : Cell(B.X,schemeStack Yv.over.left; s j,(uB.vcomp pr).vcomp (sm i.left))),
    ∃ ρ : (dmStackDerivedPullback h hU hB).obj ((dmStackDerivedPullback b (hBk j) hU).obj (X j)) ≅ Fs j,
      (dmStackDerivedPullback h hU hB).map
        ((dmStackDerivedPullback b (hBk j) hU).map (a j) ≫
          ((dmDerivedPullbackCompIso (ends j) b (dm Fv.over.left) (hBk j) hU).symm ≪≫
            dmEtaleDerivedTwoMorphism (dm Fv.over.left) hU ε₁).hom.app KF) ≫
        (dmEtaleDerivedTriangleComparison q h (uB.vcomp pr) η₁ hU (dm Fv.over.left) hB).hom.app KF ≫
        (dmDerivedPullbackCompIso pr uB (dm Fv.over.left) hC hB).hom.app KF =
      ρ.hom ≫ (Ps j).i ≫
        (bA j ((uB.vcomp pr).vcomp (sm i.left)) ζ' ≫
          (dmDerivedPullbackCompIso (sm i.left) (uB.vcomp pr) (dm Yv.over.left) (dm Fv.over.left) hB).hom.app K ≫
          (dmDerivedPullbackCompIso pr uB (dm Fv.over.left) hC hB).hom.app
            ((dmStackDerivedPullback (sm i.left) (dm Yv.over.left) (dm Fv.over.left)).obj K)) ≫
        (dmStackDerivedPullback uB hC hB).map ((dmStackDerivedPullback pr (dm Fv.over.left) hC).map Rt.r)) :
    ∃ (Z : Fin (n+1) → D[P])
      (z₀ : Z (Fin.last n) ≅ (dmStackDerivedPullback (x ≫ pr₀.left) (hBk (Fin.last n)) hP).obj (X (Fin.last n)))
      (z : ∀ j : Fin n, Z j.castSucc ≅
        (dmStackDerivedPullback (x ≫ (prA j).left) (hBk j.castSucc) hP).obj (X j.castSucc))
      (w : ∀ j : Fin (n+1), Z j ⟶
        (dmStackDerivedPullback (t ≫ sm pr(Fv.over,n+1,j)) (dm Fv.over.left) hP).obj
          KF),
      w (Fin.last n) = z₀.hom ≫ (dmStackDerivedPullback (x ≫ pr₀.left) (hBk (Fin.last n)) hP).map (a (Fin.last n)) ≫
          ((dmDerivedPullbackCompIso (ends (Fin.last n)) (x ≫ pr₀.left) (dm Fv.over.left) (hBk (Fin.last n)) hP).symm ≪≫
            dmEtaleDerivedTwoMorphism (dm Fv.over.left) hP ε₀).hom.app
              KF ∧
      (∀ j : Fin n, w j.castSucc = (z j).hom ≫ (dmStackDerivedPullback (x ≫ (prA j).left) (hBk j.castSucc) hP).map (a j.castSucc) ≫
          ((dmDerivedPullbackCompIso (ends j.castSucc) (x ≫ (prA j).left) (dm Fv.over.left) (hBk j.castSucc) hP).symm ≪≫
            dmEtaleDerivedTwoMorphism (dm Fv.over.left) hP (εr j)).hom.app
              KF) ∧
        ∃ ra : ∀ j : Fin (n+1), (pull(g,hP,hB)).obj (Z j) ≅ Fs j,
          ∀ j, (pull(g,hP,hB)).map (w j) ≫
          (dmEtaleDerivedTriangleComparison (t.vcomp (sm pr(Fv.over,n+1,j))) g (u.vcomp (sm pr(Fv.over,n+1,j)))
            (η₁ j) hP (dm Fv.over.left) hB).hom.app _ ≫
          (dmDerivedPullbackCompIso (sm pr(Fv.over,n+1,j)) u (dm Fv.over.left)
            (dm (schemePower Fv.over (n + 1)).left) hB).hom.app _ = (ra j).hom ≫ (Ps j).i ≫ (bA j _ (R j) ≫ cwAt(j)) ≫ nodeRet(j).r := by

  classical
  let rhs := fun j => (Ps j).i ≫ (bA j _ (R j) ≫ cwAt(j)) ≫ nodeRet(j).r
  have each (j : Fin (n+1)) (p : StackOver.Hom A (Bk j))
      (he : Fin.lastCases (motive := fun k => StackOver.Hom A (Bk k)) pr₀ prA j = p)
      (e : (x ≫ p.left) ≫ ends j ≅ t ≫ sm pr(Fv.over,n+1,j)) :
      ∃ ρ : pull(g,hP,hB).obj (pull(x ≫ p.left,hBk j,hP).obj (X j)) ≅ Fs j,
        pull(g,hP,hB).map (pull(x ≫ p.left,hBk j,hP).map (a j) ≫
          ((dmDerivedPullbackCompIso (ends j) (x ≫ p.left) (dm Fv.over.left) (hBk j) hP).symm ≪≫
            dmEtaleDerivedTwoMorphism (dm Fv.over.left) hP e).hom.app KF) ≫
        (dmEtaleDerivedTriangleComparison (t.vcomp (sm pr(Fv.over,n+1,j))) g (u.vcomp (sm pr(Fv.over,n+1,j)))
          (η₁ j) hP (dm Fv.over.left) hB).hom.app KF ≫
        (dmDerivedPullbackCompIso (sm pr(Fv.over,n+1,j)) u (dm Fv.over.left)
          (dm (schemePower Fv.over (n+1)).left) hB).hom.app KF = ρ.hom ≫ rhs j := by
    have c := (cA j).some
    rw [he] at c
    obtain ⟨ζ',eq⟩ := bigJFixed_arm_power_coordinate hB (dm (schemePower Fv.over (n+1)).left)
      (dm (schemePower Yv.over (n+1)).left) (dm Fv.over.left) (dm Yv.over.left) u
      (sm pr(Fv.over,n+1,j)) (sm i.left) (sm J.left) (sm pr(Yv.over,n+1,j))
      (hk j) K (bA j) (nat j) (R j)
    obtain ⟨ρ,sq⟩ := square j hP (dm (schemePower Fv.over (n+1)).left) (x ≫ p.left) g
      (t ≫ sm pr(Fv.over,n+1,j)) (sm pr(Fv.over,n+1,j)) u c e (η₁ j) ζ'
    exact ⟨ρ, sq.trans (congrArg (fun z => ρ.hom ≫ (Ps j).i ≫ z ≫ nodeRet(j).r) eq)⟩
  obtain ⟨ρ₀,sq₀⟩ := each (Fin.last n) pr₀ Fin.lastCases_last ε₀
  choose ρ sq using fun j : Fin n => each j.castSucc (prA j) (Fin.lastCases_castSucc j) (εr j)
  obtain ⟨Z,z₀,z,w,hwl,hwc,H⟩ := bigJFixed_tail_arms_power
    (Bk := fun k => (Bk k).toOver.left) (Fv := Fv) (X := X) hBk PF ends a hP hB
    (x ≫ pr₀.left) (fun j => x ≫ (prA j).left) t ε₀ εr g u η₁
  exact ⟨Z,z₀,z,w,hwl,hwc,H (Fs := Fs) rhs ρ₀ ρ sq₀ sq⟩

end HodgeAtoms.Stack
