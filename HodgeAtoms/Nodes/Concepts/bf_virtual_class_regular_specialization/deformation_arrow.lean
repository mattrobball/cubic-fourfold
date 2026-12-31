module
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.z_chart_deformation_map
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_converse
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck
universe u

set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_deformationArrow
    {K : Type u} [Field K]
    {Y' Y W Z : StackOver (Spec (CommRingCat.of K))}
    {i : StackOver.Hom Y' Y} {g : StackOver.Hom Z Y} {w : StackOver.Hom W Z}
    (D₀ : StackDeformationSpace i) (D : StackDeformationSpace w)
    (dm : StackOver.Hom D.total D₀.total)
    (hdm_par : dm.left.vcomp D₀.parameter = D.parameter)
    {T_Y T_Z : Over (Spec (CommRingCat.of K))}
    {t_Y : StackOver.Hom (schemeOverStack T_Y) Y}
    {t_Z : StackOver.Hom (schemeOverStack T_Z) Z}
    (r : T_Z.left ⟶ T_Y.left) (hrover : r ≫ T_Y.hom = T_Z.hom)
    (d_Y : Over (𝔸(PUnit.{u + 1}; T_Y.left)))
    (d_Z : Over (𝔸(PUnit.{u + 1}; T_Z.left)))
    (a_Y : StackInGroupoids.Hom (schemeStack d_Y.left) D₀.total.X)
    (ha_Y_par : a_Y.vcomp D₀.parameter =
        schemeStackMap (d_Y.hom ≫ AffineSpace.map PUnit.{u + 1} T_Y.hom))
    (a_Z : StackInGroupoids.Hom (schemeStack d_Z.left) D.total.X)
    (ha_Z_par : a_Z.vcomp D.parameter =
        schemeStackMap (d_Z.hom ≫ AffineSpace.map PUnit.{u + 1} T_Z.hom))
    (M : map dm.left ⋙ map D₀.projection.left ≅ map D.projection.left ⋙ map g.left)
    (hM : ∀ x, (M.hom.app x).base = 𝟙 _)
    (b : (map g.left).obj (schemePointObject t_Z.left) ⟶ schemePointObject t_Y.left)
    (hb : b.base = r)
    (a : (map D.projection.left).obj (schemePointObject a_Z) ⟶ schemePointObject t_Z.left)
    (ha : a.base = d_Z.hom ≫ (𝔸(PUnit.{u + 1}; T_Z.left) ↘ T_Z.left))
    (a₀ : (map D₀.projection.left).obj (schemePointObject a_Y) ⟶ schemePointObject t_Y.left)
    (ha₀ : a₀.base = d_Y.hom ≫ (𝔸(PUnit.{u + 1}; T_Y.left) ↘ T_Y.left))
    (ta₀ : Nonempty (IsTerminal (CostructuredArrow.mk a₀))) :
    ∃ m : (map dm.left).obj (schemePointObject a_Z) ⟶ schemePointObject a_Y,
      (map D₀.projection.left).map m ≫ a₀ =
        M.hom.app (schemePointObject a_Z) ≫ (map g.left).map a ≫ b ∧
      m.base ≫ d_Y.hom = d_Z.hom ≫ AffineSpace.map PUnit.{u + 1} r := by
  obtain ⟨l,hl,-⟩ := (terminal_arrow_iff a₀).mp ta₀ _ (M.hom.app (schemePointObject a_Z) ≫
    (map g.left).map a ≫ b)
  refine ⟨l,hl,?_⟩
  let m : d_Z.left ⟶ d_Y.left := l.base
  let pTY := d_Y.hom ≫ (𝔸(PUnit.{u + 1}; T_Y.left) ↘ T_Y.left)
  let pTZ := d_Z.hom ≫ (𝔸(PUnit.{u + 1}; T_Z.left) ↘ T_Z.left)
  have hproj : m ≫ pTY = pTZ ≫ r := by
    have eq : m ≫ a₀.base = (M.hom.app (schemePointObject a_Z)).base ≫ a.base ≫ b.base :=
      congrArg (fun u => u.base) hl
    rw [hM,ha,hb,ha₀] at eq
    exact eq.trans (Category.id_comp _)
  let pYfull := d_Y.hom ≫ AffineSpace.map PUnit.{u + 1} T_Y.hom
  let pZfull := d_Z.hom ≫ AffineSpace.map PUnit.{u + 1} T_Z.hom
  have hparfull : m ≫ pYfull = pZfull := by
    obtain ⟨o⟩ := nonempty_iso_of_schemePointObject_arrow
      (a_Z.vcomp (dm.left.vcomp D₀.parameter)) (a_Y.vcomp D₀.parameter)
      ((map D₀.parameter).map l) m rfl
    rw [hdm_par,ha_Z_par,ha_Y_par,← schemeStackMap_comp_eq] at o
    exact eq_of_schemeStackMap_iso o
  change m ≫ d_Y.hom = _
  have hpar_over : (m ≫ d_Y.hom) ≫ AffineSpace.map PUnit.{u + 1} T_Y.hom =
      (d_Z.hom ≫ AffineSpace.map PUnit.{u + 1} r) ≫
        AffineSpace.map PUnit.{u + 1} T_Y.hom := by
    calc (m ≫ d_Y.hom) ≫ AffineSpace.map PUnit.{u + 1} T_Y.hom
        = m ≫ pYfull := Category.assoc _ _ _
      _ = pZfull := hparfull
      _ = d_Z.hom ≫ AffineSpace.map PUnit.{u + 1} T_Z.hom := rfl
      _ = d_Z.hom ≫ AffineSpace.map PUnit.{u + 1} (r ≫ T_Y.hom) := by rw [hrover]
      _ = d_Z.hom ≫ (AffineSpace.map PUnit.{u + 1} r ≫
            AffineSpace.map PUnit.{u + 1} T_Y.hom) := by
          rw [AffineSpace.map_comp]
      _ = (d_Z.hom ≫ AffineSpace.map PUnit.{u + 1} r) ≫
            AffineSpace.map PUnit.{u + 1} T_Y.hom := (Category.assoc _ _ _).symm
  refine AffineSpace.hom_ext ?_ ?_
  · -- projection to the base
    calc (m ≫ d_Y.hom) ≫ (𝔸(PUnit.{u + 1}; T_Y.left) ↘ T_Y.left)
        = m ≫ pTY := Category.assoc _ _ _
      _ = pTZ ≫ r := hproj
      _ = (d_Z.hom ≫ (𝔸(PUnit.{u + 1}; T_Z.left) ↘ T_Z.left)) ≫ r := rfl
      _ = d_Z.hom ≫ ((𝔸(PUnit.{u + 1}; T_Z.left) ↘ T_Z.left) ≫ r) :=
          Category.assoc _ _ _
      _ = d_Z.hom ≫ (AffineSpace.map PUnit.{u + 1} r ≫
            (𝔸(PUnit.{u + 1}; T_Y.left) ↘ T_Y.left)) := by
          rw [AffineSpace.map_over]
      _ = (d_Z.hom ≫ AffineSpace.map PUnit.{u + 1} r) ≫
            (𝔸(PUnit.{u + 1}; T_Y.left) ↘ T_Y.left) :=
          (Category.assoc _ _ _).symm
  · intro i
    have hcoord := congrArg
      (fun f : d_Z.left ⟶ 𝔸(PUnit.{u + 1}; Spec (CommRingCat.of K)) =>
        f.appTop (AffineSpace.coord (Spec (CommRingCat.of K)) i)) hpar_over
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.map_appTop_coord] at hcoord
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      AffineSpace.map_appTop_coord] using hcoord

end HodgeAtoms.Stack
