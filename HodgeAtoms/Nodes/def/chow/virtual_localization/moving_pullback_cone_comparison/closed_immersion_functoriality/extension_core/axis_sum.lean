module
public import HodgeAtoms.Nodes.def.algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_public.bundleChartSection
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_axisSum {X : StackInGroupoids.{0}} {hX : IsDeligneMumford X}
    {d : ℕ} {L : StackFiniteLocallyFreeModule X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d L)
    {y t : V.total.toSchPseudofunctor.CoGrothendieck}
    {x u : X.toSchPseudofunctor.CoGrothendieck}
    (a : y ⟶ t) (k : (map V.proj).obj t ⟶ u)
    (χ : (map V.proj).obj y ⟶ x) [IsIso χ] (n : x ⟶ u)
    (ha : (map V.proj).map a ≫ k = χ ≫ n)
    (φ : Over.mk n.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
      ((totalSpaceScheme u.base).obj (L.pullback u)))
    (hu : V.universal.1 (op y) =
      (L.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map χ.op
        (bundleChartSection L n φ))
    {I : Type} [Fintype I] (b : I → L.carrier.val.obj (op u)) (r : I → Γ(x.base, ⊤))
    (ev : (L.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
      ((map V.proj).map a).op (V.universal.1 (op t)) =
      -(∑ i, χ.base.appTop (r i) • (show L.carrier.val.obj (op ((map V.proj).obj y)) from
        L.carrier.val.map ((map V.proj).map a ≫ k).op (b i)))) :
    bundleChartSection L n φ =
      -(∑ i, r i • (show L.carrier.val.obj (op x) from L.carrier.val.map n.op (b i))) := by
  let F := L.carrier.val.presheaf
  apply (ConcreteCategory.bijective_of_isIso (F.map χ.op)).injective
  refine hu.symm.trans ((V.universal.2 a.op).symm.trans (ev.trans ?_))
  rw [ha]
  change _ = (F.map χ.op).hom (-(∑ i, r i •
    (show L.carrier.val.obj (op x) from L.carrier.val.map n.op (b i))))
  rw [map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrArg (fun g => g.hom (b i)) (F.map_comp n.op χ.op)
  exact (congrArg (fun z : L.carrier.val.obj (op ((map V.proj).obj y)) => χ.base.appTop (r i) • z) h).trans
    ((L.carrier.val.map χ.op).hom.map_smul (r i) (L.carrier.val.map n.op (b i))).symm
end HodgeAtoms.Stack
