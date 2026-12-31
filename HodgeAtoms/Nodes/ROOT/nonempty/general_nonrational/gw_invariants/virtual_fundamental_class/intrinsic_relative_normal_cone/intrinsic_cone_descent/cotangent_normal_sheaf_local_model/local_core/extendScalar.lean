module
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.glueMark

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack.CotangentLocal

variable {U : Scheme.{0}} {A C T : Over U} [GrpObj A] [ModObj A C]
  [hsm : Smooth A.hom] [haf : IsAffineHom A.hom]
include hsm haf

set_option backward.isDefEq.respectTransparency false in
theorem quotientSlice_extend_scalar (x : QuotientStackObj A C T)
    (φ : ∀ {W : Over U}, (W ⟶ T) → (W ⟶ A) → (W ⟶ A))
    (hn : ∀ {W V : Over U} (k : V ⟶ W) (p : W ⟶ T) (a : W ⟶ A),
      φ (k ≫ p) (k ≫ a) = k ≫ φ p a)
    (hm : ∀ {W : Over U} (p : W ⟶ T) (a b : W ⟶ A),
      φ p (a * b) = φ p a * φ p b)
    (c : x.E ⟶ C)
    (he : letI := x.act
          ∀ {W : Over U} (a : W ⟶ A) (e : W ⟶ x.E),
          (a • e) ≫ c = φ (e ≫ x.π) a • (e ≫ c)) :
    ∃ (y : QuotientStackObj A C T) (u : x.E ⟶ y.E),
      u ≫ y.π = x.π ∧ u ≫ y.eps = c ∧
      letI := x.act
      letI := y.act
      ∀ {W : Over U} (a : W ⟶ A) (e : W ⟶ x.E),
        (a • e) ≫ u = φ (e ≫ x.π) a • (e ≫ u) := by
  letI := x.act
  letI := x.isTorsor
  letI := x.isTorsor.isFlat
  letI := x.isTorsor.isSurjective
  letI := fppfTorsor_isAffineHom (G := A) x.π
  have diff {W : Over U} (i j : W ⟶ x.E) (h : i ≫ x.π = j ≫ x.π) :
      ∃! a : W ⟶ A, a • j = i :=
    IsFppfGTorsor.existsUnique_smul_eq (G := A) x.π j i h.symm
  let δ {W : Over U} (i j : W ⟶ x.E) (h) := (diff i j h).exists.choose
  have hd {W : Over U} (i j : W ⟶ x.E) (h) : δ i j h • j = i :=
    (diff i j h).exists.choose_spec
  let r {W : Over U} (i j : W ⟶ x.E) (h) := φ (j ≫ x.π) (δ i j h)
  have hr {W : Over U} (i j : W ⟶ x.E) (h) : i ≫ c = r i j h • (j ≫ c) :=
    (congrArg (· ≫ c) (hd i j h).symm).trans (he _ _)
  have res {W V : Over U} (k : V ⟶ W) (i j : W ⟶ x.E) (h h') :
      r (k ≫ i) (k ≫ j) h' = k ≫ r i j h := by
    have e : δ (k ≫ i) (k ≫ j) h' = k ≫ δ i j h :=
      (diff _ _ h').unique (hd _ _ h') (by rw [← ModObj.comp_smul, hd i j h])
    dsimp only [r]
    rw [e, Category.assoc, hn]
  have coc {W : Over U} (i j k : W ⟶ x.E) (h g l) :
      r i j h * r j k g = r i k l := by
    have e : δ i j h * δ j k g = δ i k l :=
      (diff i k l).unique (by rw [mul_smul, hd j k g, hd i j h]) (hd i k l)
    dsimp only [r]
    rw [g, ← hm, e]
  obtain ⟨y, u, hp, hc, hw⟩ := quotientSlice_glue_mark x.π c (@r) (@hr) (@res) (@coc)
  letI := y.act
  refine ⟨y, u, hp, hc, ?_⟩
  intro W a e
  have h : (a • e) ≫ x.π = e ≫ x.π := by
    rw [Hom.smul_def, Category.assoc, x.isTorsor.actOver, lift_snd_assoc]
  have eq : δ (a • e) e h = a := (diff _ _ h).unique (hd _ _ h) rfl
  have w := hw _ _ h
  dsimp only [r] at w
  rwa [eq] at w

end HodgeAtoms.Stack.CotangentLocal
