module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_defect
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck
universe u
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_projectionComparison
    {C N W C₀ Y' D D₀ Z Y : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom C N) (b : StackInGroupoids.Hom N C₀)
    (p : StackInGroupoids.Hom N W) (π : StackInGroupoids.Hom C₀ Y')
    (t : StackInGroupoids.Hom W Y') (i : StackInGroupoids.Hom Y' Y) (hi : IsClosedImmersion i)
    (w : StackInGroupoids.Hom W Z) (g : StackInGroupoids.Hom Z Y)
    (u : StackInGroupoids.Hom C D) (v : StackInGroupoids.Hom C₀ D₀)
    (f : StackInGroupoids.Hom D D₀) (a : StackInGroupoids.Hom D Z)
    (a₀ : StackInGroupoids.Hom D₀ Y)
    (A : map b ⋙ map π ≅ map p ⋙ map t) (hA : ∀ x, (A.hom.app x).base = 𝟙 _)
    (E : map (e.vcomp b) ⋙ map v ≅ map u ⋙ map f) (hE : ∀ x, (E.hom.app x).base = 𝟙 _)
    (M : map f ⋙ map a₀ ≅ map a ⋙ map g) (hM : ∀ x, (M.hom.app x).base = 𝟙 _)
    (B : map w ⋙ map g ≅ map t ⋙ map i) (hB : ∀ x, (B.hom.app x).base = 𝟙 _)
    (U : map u ⋙ map a ≅ map (e.vcomp p) ⋙ map w) (hU : ∀ x, (U.hom.app x).base = 𝟙 _)
    (V : map π ⋙ map i ≅ map v ⋙ map a₀) (hV : ∀ x, (V.hom.app x).base = 𝟙 _) :
    ∃ μ : map (e.vcomp p) ⋙ map t ⟶ map (e.vcomp p) ⋙ map t, (∀ x, (μ.app x).base = 𝟙 _) ∧
      ∀ x, (map i).map (A.hom.app ((map e).obj x) ≫ μ.app x) =
        V.hom.app ((map (e.vcomp b)).obj x) ≫ (map a₀).map (E.hom.app x) ≫
        M.hom.app ((map u).obj x) ≫ (map g).map (U.hom.app x) ≫
        B.hom.app ((map (e.vcomp p)).obj x) := by
  let L := map (e.vcomp b) ⋙ map π
  let A' : L ≅ map (e.vcomp p) ⋙ map t :=
    NatIso.ofComponents (fun x => A.app ((map e).obj x)) (by
      intro x y l
      change (map π).map ((map (e.vcomp b)).map l) ≫ _ =
        _ ≫ (map t).map ((map (e.vcomp p)).map l)
      rw [map_vcomp_map,map_vcomp_map]
      exact A.hom.naturality ((map e).map l))
  let R : L ⋙ map i ⟶ (map (e.vcomp p) ⋙ map t) ⋙ map i :=
    Functor.whiskerLeft (map (e.vcomp b)) V.hom ≫
    Functor.whiskerRight E.hom (map a₀) ≫
    Functor.whiskerLeft (map u) M.hom ≫
    Functor.whiskerRight U.hom (map g) ≫
    Functor.whiskerLeft (map (e.vcomp p)) B.hom
  refine regularSpecialization_coneDefect (e.vcomp p) t i hi L A' R ?_
  intro x
  change (V.hom.app ((map (e.vcomp b)).obj x)).base ≫ (E.hom.app x).base ≫
    (M.hom.app ((map u).obj x)).base ≫ (U.hom.app x).base ≫
    (B.hom.app ((map (e.vcomp p)).obj x)).base = (A.hom.app ((map e).obj x)).base
  rw [hV,hE,hM,hU,hB,hA]
  change (𝟙 x.base) ≫ 𝟙 x.base ≫ 𝟙 x.base ≫ 𝟙 x.base ≫ 𝟙 x.base = 𝟙 x.base
  simp
end HodgeAtoms.Stack
