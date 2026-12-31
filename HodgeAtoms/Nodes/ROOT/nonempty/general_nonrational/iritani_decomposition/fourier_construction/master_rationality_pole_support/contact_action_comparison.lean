module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.infinite_contact_fixed_stabilizer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_section_retraction
import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.target_action_first_projection

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack

local notation "pt" K:max => Spec (CommRingCat.of K)
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Limits MonoidalCategory

theorem contact_action_comparison {S : Scheme.{0}} (G : Grp (Over S)) (Y : Over S)
    [ModObj G.X Y] {K : Type} [Field K] (k : pt K ⟶ S)
    {n : ℕ} (P : PointedPrestableFamily (pt K) n) (i : Fin n)
    (m : P.total ⟶ pullback Y.hom k) (hm : m ≫ pullback.snd Y.hom k = P.toBase)
    (φ : P.total ⟶ P.total) (hφ : φ ≫ P.toBase = P.toBase)
    (π : P.total ⟶ pt K) (hπ : P.marking i ≫ π = 𝟙 _)
    (g : pt K ⟶ G.X.left) (u : P.total ⟶ (G.X ⊗ Y).left)
    (hu : u ≫ (CartesianMonoidalCategory.fst G.X Y).left = π ≫ g)
    (hv : u ≫ (ModObj.smul (M := G.X) (X := Y)).left = φ ≫ m ≫ pullback.fst Y.hom k)
    (hw : u ≫ (CartesianMonoidalCategory.snd G.X Y).left = m ≫ pullback.fst Y.hom k) :
    ∃ a : (yonedaGrp.obj G).obj (op (Over.mk k)),
      φ ≫ m = m ≫ ((TargetPresheafAction.ofModObj G Y).act (Over.mk k) a).hom := by
  have hπ' := contact_section_retraction P i π hπ
  subst π
  have hg : g ≫ G.X.hom = k := by
    have hc : (CartesianMonoidalCategory.fst G.X Y).left ≫ G.X.hom =
        (CartesianMonoidalCategory.snd G.X Y).left ≫ Y.hom :=
      (Over.w _).trans (Over.w _).symm
    have e := congrArg (u ≫ ·) hc
    rw [← Category.assoc, hu, ← Category.assoc u, hw, Category.assoc m,
      pullback.condition, ← Category.assoc m, hm] at e
    have ee : P.toBase ≫ g ≫ G.X.hom = P.toBase ≫ k := by
      simpa only [Category.assoc] using e
    have ee' := congrArg (P.marking i ≫ ·) ee
    simpa only [← Category.assoc (P.marking i) P.toBase, P.marking_comp_toBase, Category.id_comp] using ee'
  let a : Over.mk k ⟶ G.X := Over.homMk g hg
  refine ⟨a, pullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, Category.assoc]
    refine Eq.trans ?_ (congrArg (m ≫ ·) (ofModObj_act_fst G Y (Over.mk k) a)).symm
    let V : Over S := Over.mk (pullback.snd Y.hom k ≫ k)
    let q : V ⟶ Over.mk k := Over.homMk (pullback.snd Y.hom k)
    let y : V ⟶ Y := Over.homMk (pullback.fst Y.hom k) pullback.condition
    let p := CartesianMonoidalCategory.lift (q ≫ a) y
    have hp : m ≫ p.left = u := by
      change (m ≫ p.left : P.total ⟶ pullback G.X.hom Y.hom) = u
      apply pullback.hom_ext
      · rw [Category.assoc]
        have eq := congrArg Over.Hom.left (CartesianMonoidalCategory.lift_fst (q ≫ a) y)
        change p.left ≫ pullback.fst G.X.hom Y.hom = pullback.snd Y.hom k ≫ g at eq
        rw [eq, ← Category.assoc, hm]
        exact hu.symm
      · rw [Category.assoc]
        have eq := congrArg Over.Hom.left (CartesianMonoidalCategory.lift_snd (q ≫ a) y)
        change p.left ≫ pullback.snd G.X.hom Y.hom = pullback.fst Y.hom k at eq
        rw [eq]
        exact hw.symm
    change _ = m ≫ (p ≫ ModObj.smul (M := G.X) (X := Y)).left
    rw [Over.comp_left, ← Category.assoc m, hp]
    exact hv.symm
  · rw [Category.assoc, Category.assoc]
    refine Eq.trans ?_ (congrArg (m ≫ ·)
      ((TargetPresheafAction.ofModObj G Y).act_snd (Over.mk k) a)).symm
    rw [hm, hφ]
    exact hm.symm

end HodgeAtoms
