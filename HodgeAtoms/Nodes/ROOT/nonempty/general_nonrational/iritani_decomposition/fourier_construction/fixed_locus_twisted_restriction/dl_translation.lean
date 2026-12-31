module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_expand
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dl_face
public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- On a point section, the two face laws make the cotangent
linearization inverse to the differential of translation. -/
theorem bigJFixed_dl_translation {M B U V : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hV : IsAlgebraicStack V)
    {g : St M ⟶ St B} {r : St U ⟶ St V}
    {p a : St U ⟶ St M} {P : St V ⟶ St B} {j : St M ⟶ St U}
    {i : St B ⟶ St V} {k : St M ⟶ St M}
    (cp : p ≫ g ≅ r ≫ P) (ca : a ≫ g ≅ r ≫ P) (b : j ≫ r ≅ g ≫ i)
    (ep : j ≫ p ≅ 𝟙 _) (ea : j ≫ a ≅ k) (β : i ≫ P ≅ 𝟙 _) (ck : k ≫ g ≅ g ≫ 𝟙 _)
    (hp : ∀ T x, cellAt cp.hom T ((j.app T).toFunctor.obj x) ≫
      (P.app T).toFunctor.map (cellAt b.hom T x) ≫ cellAt β.hom T ((g.app T).toFunctor.obj x) =
      (g.app T).toFunctor.map (cellAt ep.hom T x) ≫ cellAt ((λ_ g) ≪≫ (ρ_ g).symm).hom T x)
    (ha : ∀ T x, cellAt ca.hom T ((j.app T).toFunctor.obj x) ≫
      (P.app T).toFunctor.map (cellAt b.hom T x) ≫ cellAt β.hom T ((g.app T).toFunctor.obj x) =
      (g.app T).toFunctor.map (cellAt ea.hom T x) ≫ cellAt ck.hom T x)
    (A : RelativeDmCotangentPresentation g) (R : RelativeDmCotangentPresentation r)
    (d : (dmStackDerivedPullback p hM hU).obj (A.cotangentObject hM hB) ⟶
      (dmStackDerivedPullback a hM hU).obj (A.cotangentObject hM hB))
    (hm : d ≫ (RelativeDmCotangentDescent hM hU hB hV g r a P ca A R).val =
      (RelativeDmCotangentDescent hM hU hB hV g r p P cp A R).val) :
    let K := A.cotangentObject hM hB
    (dmStackDerivedPullback j hU hM).map d ≫
      (dmEtaleDerivedTriangleComparison a j k ea hU hM hM).hom.app K ≫
      (RelativeDmCotangentDescent hM hM hB hB g g k (𝟙 _) ck A A).val =
    (dmEtaleDerivedTriangleComparison p j (Pseudofunctor.StrongTrans.id (St M)) ep hU hM hM).hom.app K ≫
      (dmDerivedPullbackIdentityIso M hM).hom.app K := by
  intro K
  let e := (λ_ g) ≪≫ (ρ_ g).symm
  have u := bigJFixed_dl_face hM hU hM hB hV cp b ep β e hp A R A
  have v := bigJFixed_dl_face hM hU hM hB hV ca b ea β ck ha A R A
  have hi := (relativeDmCotangent_pasting hM hM hM hB hB hB (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) e e A A A).1
  unfold K
  rw [← v, ← Category.assoc, ← Functor.map_comp, hm, u, hi]
  rfl

end HodgeAtoms.Stack
