module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Limits

/-!
Reassociated lift factorization for the projective action associativity
law: over any bundle projection, precomposing the lift of the second
projection and the whiskered projection with the associator and one
action factors through the reassociation inclusion followed by the
pullback map whose components are the `r`-step of the action and the
second projection followed by `b`.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- For any map `π_over : P_over ⟶ Over.mk p` over `S` (the bundle
projection, as a morphism in `Over S`) and a `G`-action on `Over.mk p`,
the reassociated action lift into the pullback of `π_over.left` along `q`
factors as the inclusion into the pullback along `r ≫ q` followed by
`Lmap`. Here `r` is the underlying map of the associator followed by the
second projection, and `b` is the underlying map of the associator
followed by the whiskered action. The lift's components are the second
projection to `P_over` and `G ◁ π_over`. The morphism `smul` over `S`
from `G ⊗ P_over` to `P_over` has underlying map `liftP ≫ act1`; no
action law on `P_over` is assumed. `act1` lies over the action on
`Over.mk p`. The inclusion's components are the second projection and
`(G ⊗ G) ◁ π_over`. `mapr` is the pullback map along `r`, and `Lmap` has
components `mapr ≫ act1` and the second projection followed by `b`. The
proof uses `whiskerLeft_snd` and `associator_naturality_right`. No
projective bundle or sheaf cocycle is used. -/
@[blueprint "projective_action_reassoc_lift"]
theorem projectiveActionReassocLift
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    {P_over : Over S} (π_over : P_over ⟶ Over.mk p)
    (q : (G ⊗ Over.mk p).left ⟶ X)
    {liftP : (G ⊗ P_over).left ⟶ Limits.pullback π_over.left q}
    (hlift_fst : liftP ≫ Limits.pullback.fst π_over.left q =
      (Over.forget S).map (snd G P_over))
    (hlift_snd : liftP ≫ Limits.pullback.snd π_over.left q =
      (Over.forget S).map (G ◁ π_over))
    {act1 : Limits.pullback π_over.left q ⟶ P_over.left}
    (hact1 : act1 ≫ π_over.left =
      Limits.pullback.snd π_over.left q ≫
        (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))
    (smul : G ⊗ P_over ⟶ P_over)
    (hsmul_left : (Over.forget S).map smul = liftP ≫ act1)
    (r b : ((G ⊗ G) ⊗ Over.mk p).left ⟶ (G ⊗ Over.mk p).left)
    (hr : ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ Over.mk p)).left = r)
    (hb : ((α_ G G (Over.mk p)).hom ≫
        (G ◁ ModObj.smul (M := G) (X := Over.mk p))).left = b)
    {incl : ((G ⊗ G) ⊗ P_over).left ⟶ Limits.pullback π_over.left (r ≫ q)}
    (hincl_fst : incl ≫ Limits.pullback.fst π_over.left (r ≫ q) =
      (snd (G ⊗ G) P_over).left)
    (hincl_snd : incl ≫ Limits.pullback.snd π_over.left (r ≫ q) =
      ((G ⊗ G) ◁ π_over).left)
    {mapr : Limits.pullback π_over.left (r ≫ q) ⟶ Limits.pullback π_over.left q}
    (hmapr_fst : mapr ≫ Limits.pullback.fst π_over.left q =
      Limits.pullback.fst π_over.left (r ≫ q))
    (hmapr_snd : mapr ≫ Limits.pullback.snd π_over.left q =
      Limits.pullback.snd π_over.left (r ≫ q) ≫ r)
    {Lmap : Limits.pullback π_over.left (r ≫ q) ⟶ Limits.pullback π_over.left q}
    (hL_fst : Lmap ≫ Limits.pullback.fst π_over.left q = mapr ≫ act1)
    (hL_snd : Lmap ≫ Limits.pullback.snd π_over.left q =
      Limits.pullback.snd π_over.left (r ≫ q) ≫ b) :
    (α_ G G P_over).hom.left ≫ (G ◁ smul).left ≫ liftP = incl ≫ Lmap := by
  set t_over : (G ⊗ G) ⊗ P_over ⟶ G ⊗ P_over :=
    (α_ G G P_over).hom ≫ snd G (G ⊗ P_over) with htdef
  have hsmulπ : smul ≫ π_over =
      (G ◁ π_over) ≫ ModObj.smul (M := G) (X := Over.mk p) := by
    apply Over.OverMorphism.ext
    simp only [Over.comp_left]
    rw [← Over.forget_map, hsmul_left]
    calc (liftP ≫ act1) ≫ π_over.left
        = liftP ≫ (Limits.pullback.snd π_over.left q ≫
            (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))) := by
          rw [Category.assoc, hact1]
      _ = (liftP ≫ Limits.pullback.snd π_over.left q) ≫
            (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) :=
          (Category.assoc _ _ _).symm
      _ = (G ◁ π_over).left ≫
            (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) := by
          rw [hlift_snd, Over.forget_map]
      _ = ((G ◁ π_over) ≫ ModObj.smul (M := G) (X := Over.mk p)).left := by
          rw [Over.comp_left, Over.forget_map]
  have hOver_fst : (α_ G G P_over).hom ≫ (G ◁ smul) ≫ snd G P_over =
      t_over ≫ smul := by
    rw [htdef, whiskerLeft_snd, Category.assoc]
  have hOver_snd : (α_ G G P_over).hom ≫ (G ◁ smul) ≫ (G ◁ π_over) =
      ((G ⊗ G) ◁ π_over) ≫ ((α_ G G (Over.mk p)).hom ≫
        (G ◁ ModObj.smul (M := G) (X := Over.mk p))) := by
    have step1 : (G ◁ smul) ≫ (G ◁ π_over) =
        (G ◁ (G ◁ π_over)) ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p)) := by
      rw [← whiskerLeft_comp, hsmulπ, whiskerLeft_comp]
    calc (α_ G G P_over).hom ≫ (G ◁ smul) ≫ (G ◁ π_over)
        = (α_ G G P_over).hom ≫ ((G ◁ (G ◁ π_over)) ≫
            (G ◁ ModObj.smul (M := G) (X := Over.mk p))) := by rw [step1]
      _ = ((α_ G G P_over).hom ≫ (G ◁ (G ◁ π_over))) ≫
            (G ◁ ModObj.smul (M := G) (X := Over.mk p)) :=
          (Category.assoc _ _ _).symm
      _ = (((G ⊗ G) ◁ π_over) ≫ (α_ G G (Over.mk p)).hom) ≫
            (G ◁ ModObj.smul (M := G) (X := Over.mk p)) := by
          rw [← associator_naturality_right]
      _ = ((G ⊗ G) ◁ π_over) ≫ ((α_ G G (Over.mk p)).hom ≫
            (G ◁ ModObj.smul (M := G) (X := Over.mk p))) :=
          Category.assoc _ _ _
  have hOver_t_snd : t_over ≫ (G ◁ π_over) =
      ((G ⊗ G) ◁ π_over) ≫ ((α_ G G (Over.mk p)).hom ≫
        snd G (G ⊗ Over.mk p)) := by
    calc t_over ≫ (G ◁ π_over)
        = (α_ G G P_over).hom ≫ (snd G (G ⊗ P_over) ≫ (G ◁ π_over)) := by
          rw [htdef, Category.assoc]
      _ = (α_ G G P_over).hom ≫ ((G ◁ (G ◁ π_over)) ≫ snd G (G ⊗ Over.mk p)) := by
          rw [← whiskerLeft_snd]
      _ = ((α_ G G P_over).hom ≫ (G ◁ (G ◁ π_over))) ≫ snd G (G ⊗ Over.mk p) :=
          (Category.assoc _ _ _).symm
      _ = (((G ⊗ G) ◁ π_over) ≫ (α_ G G (Over.mk p)).hom) ≫
            snd G (G ⊗ Over.mk p) := by
          rw [← associator_naturality_right]
      _ = ((G ⊗ G) ◁ π_over) ≫ ((α_ G G (Over.mk p)).hom ≫
            snd G (G ⊗ Over.mk p)) :=
          Category.assoc _ _ _
  have hOver_t_fst : t_over ≫ snd G P_over = snd (G ⊗ G) P_over := by
    rw [htdef, Category.assoc]
    exact associator_hom_snd_snd G G P_over
  have hN0 : t_over.left ≫ liftP = incl ≫ mapr := by
    apply Limits.pullback.hom_ext
    · calc (t_over.left ≫ liftP) ≫ Limits.pullback.fst π_over.left q
          = t_over.left ≫ (snd G P_over).left := by
            rw [Category.assoc, hlift_fst, Over.forget_map]
        _ = (snd (G ⊗ G) P_over).left := by
            rw [← Over.comp_left, hOver_t_fst]
        _ = (incl ≫ mapr) ≫ Limits.pullback.fst π_over.left q := by
            rw [Category.assoc, hmapr_fst, hincl_fst]
    · calc (t_over.left ≫ liftP) ≫ Limits.pullback.snd π_over.left q
          = t_over.left ≫ (G ◁ π_over).left := by
            rw [Category.assoc, hlift_snd, Over.forget_map]
        _ = ((G ⊗ G) ◁ π_over).left ≫ r := by
            rw [← Over.comp_left, hOver_t_snd, Over.comp_left, hr]
        _ = (incl ≫ mapr) ≫ Limits.pullback.snd π_over.left q := by
            rw [Category.assoc, hmapr_snd, ← Category.assoc, hincl_snd]
  have hsmul_underlying : smul.left = liftP ≫ act1 := by
    simpa only [Over.forget_map] using hsmul_left
  have hMN : (α_ G G P_over).hom.left ≫ (G ◁ smul).left ≫ liftP =
      incl ≫ Lmap := by
    apply Limits.pullback.hom_ext
    · have h1 := congrArg (fun f : (G ⊗ G) ⊗ P_over ⟶ P_over => f.left) hOver_fst
      simp only [Over.comp_left] at h1
      calc ((α_ G G P_over).hom.left ≫ (G ◁ smul).left ≫ liftP) ≫
            Limits.pullback.fst π_over.left q
          = (α_ G G P_over).hom.left ≫ (G ◁ smul).left ≫ (snd G P_over).left := by
            simp only [Category.assoc, hlift_fst, Over.forget_map]
        _ = t_over.left ≫ smul.left := h1
        _ = t_over.left ≫ (liftP ≫ act1) := by rw [hsmul_underlying]
        _ = (t_over.left ≫ liftP) ≫ act1 := (Category.assoc _ _ _).symm
        _ = (incl ≫ mapr) ≫ act1 := by rw [hN0]
        _ = incl ≫ (mapr ≫ act1) := Category.assoc _ _ _
        _ = incl ≫ (Lmap ≫ Limits.pullback.fst π_over.left q) := by rw [← hL_fst]
        _ = (incl ≫ Lmap) ≫ Limits.pullback.fst π_over.left q :=
            (Category.assoc _ _ _).symm
    · have h1 := congrArg
          (fun f : (G ⊗ G) ⊗ P_over ⟶ G ⊗ Over.mk p => f.left) hOver_snd
      conv at h1 =>
        lhs
        rw [Over.comp_left, Over.comp_left]
      conv at h1 =>
        rhs
        rw [Over.comp_left, hb]
      calc ((α_ G G P_over).hom.left ≫ (G ◁ smul).left ≫ liftP) ≫
            Limits.pullback.snd π_over.left q
          = (α_ G G P_over).hom.left ≫ (G ◁ smul).left ≫ (G ◁ π_over).left := by
            simp only [Category.assoc, hlift_snd, Over.forget_map]
        _ = ((G ⊗ G) ◁ π_over).left ≫ b := h1
        _ = (incl ≫ Limits.pullback.snd π_over.left (r ≫ q)) ≫ b := by
            rw [hincl_snd]
        _ = incl ≫ (Limits.pullback.snd π_over.left (r ≫ q) ≫ b) :=
            Category.assoc _ _ _
        _ = incl ≫ (Lmap ≫ Limits.pullback.snd π_over.left q) := by rw [← hL_snd]
        _ = (incl ≫ Lmap) ≫ Limits.pullback.snd π_over.left q :=
            (Category.assoc _ _ _).symm
  exact hMN

end HodgeAtoms
