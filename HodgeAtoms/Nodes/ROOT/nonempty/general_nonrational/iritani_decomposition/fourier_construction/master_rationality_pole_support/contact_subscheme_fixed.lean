module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.infinite_contact_fixed_stabilizer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.projective_line_center
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

theorem contact_subscheme_fixed {S : Scheme.{0}} (G H : Grp (Over S)) (ρ : H ⟶ G)
    (X : Over S) [ModObj G.X X] (D : X.left.IdealSheafData)
    (hfix : ∃ (Y : Over S) (j : Y ⟶ X), IsClosedImmersion j.left ∧ j.left.ker = D ∧
      letI := ModObj.trivialAction G.X Y
      IsModHom G.X j) :
    letI := Mod.scalarRestriction ρ.hom.hom X
    Over.homMk D.subschemeι rfl ∈
      (fixedPointFunctor H.X X).obj (op (Over.mk (D.subschemeι ≫ X.hom))) ∧
    D.comap (ModObj.smul (M := H.X) (X := X)).left = D.comap (snd H.X X).left := by
  letI := Mod.scalarRestriction ρ.hom.hom X
  obtain ⟨Y,j,hj,rfl,he⟩ := hfix
  letI := ModObj.trivialAction G.X Y
  haveI : IsModHom G.X j := he
  have h0 : (G.X ◁ j) ≫ ModObj.smul (M := G.X) (X := X) = snd G.X Y ≫ j :=
    he.1.symm
  have h1 : (H.X ◁ j) ≫ ModObj.smul (M := H.X) (X := X) = snd H.X Y ≫ j := by
    change (H.X ◁ j) ≫ (ρ.hom.hom ▷ X) ≫ ModObj.smul (M := G.X) (X := X) = _
    rw [← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, h0,
      ← Category.assoc, CartesianMonoidalCategory.whiskerRight_snd]
  refine ⟨?_, comap_ker_smul_eq_of_fixed j h1⟩
  let Z := Over.mk (j.left.ker.subschemeι ≫ X.hom)
  let l := IsClosedImmersion.lift j.left j.left.ker.subschemeι j.left.ker.ker_subschemeι.ge
  have hl : l ≫ j.left = j.left.ker.subschemeι := IsClosedImmersion.lift_fac j.left j.left.ker.subschemeι j.left.ker.ker_subschemeι.ge
  let k : Z ⟶ Y := Over.homMk l (by rw [← Over.w j, ← Category.assoc, hl]; rfl)
  have hk : k ≫ j = (Over.homMk j.left.ker.subschemeι rfl : Z ⟶ X) := Over.OverMorphism.ext hl
  have hm : k ≫ j ∈ (fixedPointFunctor H.X X).obj (op Z) :=
    (fixedPointFunctor H.X X).map k.op h1
  rw [hk] at hm
  exact hm

end HodgeAtoms
