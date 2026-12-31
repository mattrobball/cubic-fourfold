module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.Sites.Modules.InverseImage.AbelianSheaf
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import TauCeti.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.AB
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.constant_z_generator

public section

open CategoryTheory MonoidalCategory

universe w

namespace HodgeAtoms.Stack

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

/-- The map from the constant integers to the abelian inverse image of the
constant integers sends the chosen generator of the constant integers to the
inverse image of the chosen generator through the comparison on terminal
sheaves. On sections at one, the sheafification adjoint of its composite with
any map out of the constant integer sheaf into an abelian sheaf equals the
inverse image of the corresponding adjoint. This form can be iterated on
composite paths. -/
@[blueprint "HodgeAtoms.Stack.abelianInverseImage_constantZ_comp"]
theorem abelianInverseImage_constantZ_comp
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J AddCommGrpCat.{w}] [HasSheafify K AddCommGrpCat.{w}]
    (g : Stacks.MorphismOfTopoi (Sheaf K (Type w)) (Sheaf J (Type w)))
    (t : 𝟙_ (Sheaf K (Type w)) ⟶ g.inverseImage.obj (𝟙_ (Sheaf J (Type w)))) :
    let Z := AddCommGrpCat.of (ULift.{w} ℤ)
    let ZJ := (constantSheaf J AddCommGrpCat.{w}).obj Z
    let ZK := (constantSheaf K AddCommGrpCat.{w}).obj Z
    let U := sheafCompose J (forget AddCommGrpCat.{w})
    let V := sheafCompose K (forget AddCommGrpCat.{w})
    let G := Stacks.CategoryTheory.Sites.abelianInverseImage g
    let sK := (constantZGenerator_exists K).choose
    let sJ := (constantZGenerator_exists J).choose
    ∃ k : ZK ⟶ G.obj ZJ, sK ≫ V.map k = t ≫ g.inverseImage.map sJ ∧
      ∀ (A : Sheaf J AddCommGrpCat.{w}) (a : ZJ ⟶ A)
        (x : 𝟙_ (Sheaf J (Type w)) ⟶ U.obj A),
        (∀ W, (((sheafificationAdjunction J AddCommGrpCat.{w}).homEquiv
          ((Functor.const Cᵒᵖ).obj Z) A a).app W) (ULift.up 1) =
          x.hom.app W PUnit.unit) →
        ∀ W, (((sheafificationAdjunction K AddCommGrpCat.{w}).homEquiv
          ((Functor.const Dᵒᵖ).obj Z) (G.obj A) (k ≫ G.map a)).app W) (ULift.up 1) =
          (t ≫ g.inverseImage.map x).hom.app W PUnit.unit := by
  intro Z ZJ ZK U V G sK sJ
  obtain ⟨k, hk⟩ := ((constantZGenerator_exists K).choose_spec (G.obj ZJ)).1.surjective
    (t ≫ g.inverseImage.map sJ)
  have hk' : sK ≫ V.map k = t ≫ g.inverseImage.map sJ := hk
  refine ⟨k, hk', ?_⟩
  intro A a x hx W
  have ha : sJ ≫ U.map a = x := by
    ext W' p
    exact ((constantZGenerator_exists J).choose_spec A).2 a W' |>.trans (hx W')
  have hmap : V.map (G.map a) = g.inverseImage.map (U.map a) := rfl
  have h1 : sK ≫ V.map (k ≫ G.map a) = sK ≫ (V.map k ≫ V.map (G.map a)) := by
    rw [V.map_comp]
  have h2 : sK ≫ (V.map k ≫ V.map (G.map a)) = (sK ≫ V.map k) ≫ V.map (G.map a) := by
    rw [Category.assoc]
  have h3 : (sK ≫ V.map k) ≫ V.map (G.map a) =
      (t ≫ g.inverseImage.map sJ) ≫ g.inverseImage.map (U.map a) := by
    rw [hk']
    exact congrArg (fun m => (t ≫ g.inverseImage.map sJ) ≫ m) hmap
  have h4 : (t ≫ g.inverseImage.map sJ) ≫ g.inverseImage.map (U.map a) =
      t ≫ (g.inverseImage.map sJ ≫ g.inverseImage.map (U.map a)) := by
    rw [Category.assoc]
  have h5 : t ≫ (g.inverseImage.map sJ ≫ g.inverseImage.map (U.map a)) =
      t ≫ g.inverseImage.map (sJ ≫ U.map a) := by
    rw [← g.inverseImage.map_comp]
  have h6 : t ≫ g.inverseImage.map (sJ ≫ U.map a) = t ≫ g.inverseImage.map x := by
    rw [ha]
  have hcomp : sK ≫ V.map (k ≫ G.map a) = t ≫ g.inverseImage.map x :=
    h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
  have hfin : (sK ≫ V.map (k ≫ G.map a)).hom.app W PUnit.unit =
      (t ≫ g.inverseImage.map x).hom.app W PUnit.unit :=
    congrArg (fun m => m.hom.app W PUnit.unit) hcomp
  exact ((constantZGenerator_exists K).choose_spec (G.obj A)).2 (k ≫ G.map a) W
    |>.symm.trans hfin

end HodgeAtoms.Stack

