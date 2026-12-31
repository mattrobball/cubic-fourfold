module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_coefficient

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- A point of the group acts on the node through its target coefficient. -/
def bigJFixed_node_action {S : Scheme.{0}} {W T J : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hS : IsDeligneMumford (schemeStack S)) (hT : IsDeligneMumford T)
    (p a : StackInGroupoids.Hom T (schemeStack S))
    (group : StackInGroupoids.Hom T J) (point : StackInGroupoids.Hom W J)
    (K : D[schemeStack S])
    (α : (dmStackDerivedPullback a hS hT).obj K ⟶ (dmStackDerivedPullback p hS hT).obj K)
    (t : StackInGroupoids.Hom W (schemeStack S))
    (b : (dmStackDerivedPullback t hS hW).obj K ⟶ (dmStackDerivedPullback t hS hW).obj K) : Prop :=
  ∃ (j : StackInGroupoids.Hom W T) (u : Cell(W,schemeStack S;j.vcomp p,t))
    (v : Cell(W,schemeStack S;j.vcomp a,t)),
    Nonempty Cell(W,J;j.vcomp group,point) ∧
    bigJFixed_target_coefficient hS hT hW p a j u v K α b

end HodgeAtoms.Stack
