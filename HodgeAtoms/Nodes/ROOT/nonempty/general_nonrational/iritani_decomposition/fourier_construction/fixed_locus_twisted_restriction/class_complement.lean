module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_side_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.functor_seed_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped ZeroObject Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1 dmStackDerivedPullback_additive
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pull(" f "," hX "," hY ")" => dmStackDerivedPullback f hX hY

variable {S : Scheme.{0}} {n : ℕ} {B : Fin (n+1) → StackOver S} {X P U : StackOver S}
    {C : StackInGroupoids.{0}}
    (hB : ∀ j, IsDeligneMumford (B j).toOver.left) (hX : IsDeligneMumford X.toOver.left)
    (hP : IsDeligneMumford P.X) (hU : IsDeligneMumford U.X) (hC : IsDeligneMumford C)
    (pr₀ : StackOver.Hom X (B (Fin.last n))) (prA : ∀ j : Fin n, StackOver.Hom X (B j.castSucc))
    (x : StackInGroupoids.Hom P.X X.toOver.left) (y : StackInGroupoids.Hom P.X C) (g : StackInGroupoids.Hom U.X P.X)
    (wa : ∀ j, StackOver.Hom U (B j))
    (N : ∀ j, D[(B j).toOver.left]) (Ca : Fin (n+1) → D[U.X])

/-- When the centre complement is zero, the pulled back complement of the product
identifies with the sum of the arm complements in their original order, with the seed last. -/
theorem bigJFixed_class_complement
    (cells : ∀ j, Nonempty Cell(U.X,(B j).toOver.left;g.vcomp (x.vcomp
      (Fin.lastCases (motive := fun k => StackOver.Hom X (B k)) pr₀ prA j).left), (wa j).left))
    (arm : ∀ j, Nonempty (pull((wa j).left,hB j,hU).obj (N j) ≅ Ca j)) :
    Nonempty (pull(g,hP,hU).obj (pull(x,hX,hP).obj
      (pull(pr₀.left,hB (Fin.last n),hX).obj (N (Fin.last n)) ⊞
        ⨁ fun j : Fin n => pull((prA j).left,hB j.castSucc,hX).obj (N j.castSucc)) ⊞
      pull(y,hC,hP).obj (0 : D[C])) ≅ ⨁ Ca) := by
  let proj := Fin.lastCases (motive := fun k => StackOver.Hom X (B k)) pr₀ prA
  let H := pull(x,hX,hP) ⋙ pull(g,hP,hU)
  have : H.Additive := by
    unfold H
    infer_instance
  have cmp (j : Fin (n+1)) (pr : StackOver.Hom X (B j)) (eq : proj j = pr) :
      Ca j ≅ pull(g,hP,hU).obj (pull(x,hX,hP).obj (pull(pr.left,hB j,hX).obj (N j))) := by
    have c := (cells j).some
    change Cell(U.X,(B j).toOver.left;g.vcomp (x.vcomp (proj j).left), (wa j).left) at c
    rw [eq] at c
    exact (arm j).some.symm ≪≫
      (dmEtaleDerivedTwoMorphism (hB j) hU c).symm.app (N j) ≪≫
      (dmDerivedPullbackCompIso (x.vcomp pr.left) g (hB j) hP hU).app (N j) ≪≫
      pull(g,hP,hU).mapIso ((dmDerivedPullbackCompIso pr.left x (hB j) hX hP).app (N j))
  obtain ⟨e,-⟩ := bigJFixed_functor_seed_family H (P := Ca)
    (X₀ := pull(pr₀.left,hB (Fin.last n),hX).obj (N (Fin.last n)))
    (X := fun j : Fin n => pull((prA j).left,hB j.castSucc,hX).obj (N j.castSucc))
    (cmp (Fin.last n) pr₀ Fin.lastCases_last)
    (fun j => cmp j.castSucc (prA j) (Fin.lastCases_castSucc j))
  have hz := pull(g,hP,hU).map_isZero (pull(y,hC,hP).map_isZero (isZero_zero D[C]))
  exact ⟨@asIso _ _ _ _ _ (pull(g,hP,hU).isIso_map_biprod_fst_of_isZero _ _ hz) ≪≫ e.symm⟩

end HodgeAtoms.Stack
