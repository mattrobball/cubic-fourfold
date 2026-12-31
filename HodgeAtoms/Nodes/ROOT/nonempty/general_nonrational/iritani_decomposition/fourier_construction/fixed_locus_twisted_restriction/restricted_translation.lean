module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torus_section
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_action
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms HodgeAtoms.Stack MonoidalCategory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms.Stack
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


/-- Restricting an action and translating agrees with translating by
the image of the point for the original action. -/
theorem bigJFixed_restricted_translation {S : Scheme.{0}} (T G : Grp (Over S)) (ρ : G ⟶ T)
    (D : Over S) [ModObj T.X D] (t : 𝟙_ (Over S) ⟶ G.X) :
    let a := (SemiCartesianMonoidalCategory.toUnit D ≫ (t ≫ ρ.hom.hom)) • (𝟙 D)
    letI : ModObj G.X D := Mod.scalarRestriction ρ.hom.hom D
    (SemiCartesianMonoidalCategory.toUnit D ≫ t) • (𝟙 D) = a := by
  dsimp only
  simp only [Hom.smul_def, Mod.scalarRestriction_smul]
  rw [← Category.assoc]
  congr 1
  ext <;> simp
end HodgeAtoms.Stack
