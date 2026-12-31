module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory

public noncomputable section

set_option autoImplicit false

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- A comparison of the pulled-back presented obstruction arrows with a common
representative identifies the presented obstruction arrows of two source theories,
hence transfers base-change compatibility: if the first source is compatible with
a common target theory, then so is the second. -/
@[blueprint "HodgeAtoms.Stack.forgettingPresentedArrows"]
theorem forgettingPresentedArrows
    {X0 X1 Xd B0 B1 Cd : StackInGroupoids.{u}}
    {p0 : StackInGroupoids.Hom X0 B0}
    {p1 : StackInGroupoids.Hom X1 B1}
    {d : StackInGroupoids.Hom Xd Cd}
    {hX0 : IsDeligneMumford X0} {hX1 : IsDeligneMumford X1}
    {hXd : IsDeligneMumford Xd}
    {hB0 : IsAlgebraicStack B0} {hB1 : IsAlgebraicStack B1}
    {hCd : IsAlgebraicStack Cd}
    (E0 : RelativePerfectObstructionTheory p0 hX0 hB0)
    (E1 : RelativePerfectObstructionTheory p1 hX1 hB1)
    (E : RelativePerfectObstructionTheory d hXd hCd)
    (g0 : StackInGroupoids.Hom Xd X0) (i0 : StackInGroupoids.Hom Cd B0)
    (e0 : (g0 ≫ p0 : Xd.toSchPseudofunctor ⟶ B0.toSchPseudofunctor) ≅ d ≫ i0)
    (g1 : StackInGroupoids.Hom Xd X1) (i1 : StackInGroupoids.Hom Cd B1)
    (e1 : (g1 ≫ p1 : Xd.toSchPseudofunctor ⟶ B1.toSchPseudofunctor) ≅ d ≫ i1)
    (hOld : E0.IsBaseChangeCompatible E g0 i0 e0)
    (I0 : RelativeDmCotangentPresentation p0)
    (I1 : RelativeDmCotangentPresentation p1)
    (A0 : DerivedCategory (DifferentialStackModules X0))
    (A1 : DerivedCategory (DifferentialStackModules X1))
    (φ0 : A0 ⟶ I0.cotangentObject hX0 hB0)
    (φ1 : A1 ⟶ I1.cotangentObject hX1 hB1)
    (real0 : ∃ (h : E0.presentation = I0)
      (u : DerivedCategory.Q.obj E0.resolution ≅ A0),
      u.hom ≫ φ0 =
        E0.morphism ≫ eqToHom (congrArg (fun P => P.cotangentObject hX0 hB0) h))
    (real1 : ∃ (h : E1.presentation = I1)
      (u : DerivedCategory.Q.obj E1.resolution ≅ A1),
      u.hom ≫ φ1 =
        E1.morphism ≫ eqToHom (congrArg (fun P => P.cotangentObject hX1 hB1) h))
    (Z0 Z1 : DerivedCategory (DifferentialStackModules Xd))
    (eps0 : (dmStackDerivedPullback g0 hX0 hXd).obj A0 ≅ Z0)
    (eps1 : (dmStackDerivedPullback g1 hX1 hXd).obj A1 ≅ Z1)
    (ψ0 : Z0 ⟶ E.presentation.cotangentObject hXd hCd)
    (ψ1 : Z1 ⟶ E.presentation.cotangentObject hXd hCd)
    (hEps0 : eps0.hom ≫ ψ0 =
      (dmStackDerivedPullback g0 hX0 hXd).map φ0 ≫
        (RelativeDmCotangentDescent hX0 hXd hB0 hCd p0 d g0 i0 e0
          I0 E.presentation).val)
    (hEps1 : eps1.hom ≫ ψ1 =
      (dmStackDerivedPullback g1 hX1 hXd).map φ1 ≫
        (RelativeDmCotangentDescent hX1 hXd hB1 hCd p1 d g1 i1 e1
          I1 E.presentation).val)
    (j : Z0 ≅ Z1)
    (hj : j.hom ≫ ψ1 = ψ0) :
    E1.IsBaseChangeCompatible E g1 i1 e1 := by
  obtain ⟨hp0, u0, hu0⟩ := real0
  obtain ⟨hp1, u1, hu1⟩ := real1
  subst I0
  subst I1
  simp only [eqToHom_refl, Category.comp_id] at hu0 hu1
  obtain ⟨comp0, hcomp0⟩ := hOld
  refine ⟨(dmStackDerivedPullback g1 hX1 hXd).mapIso u1 ≪≫ eps1 ≪≫ j.symm ≪≫
    eps0.symm ≪≫ ((dmStackDerivedPullback g0 hX0 hXd).mapIso u0).symm ≪≫ comp0, ?_⟩
  have hu0' : u0.inv ≫ E0.morphism = φ0 := by
    rw [← hu0, Iso.inv_hom_id_assoc]
  have hmap0 : (dmStackDerivedPullback g0 hX0 hXd).map u0.inv ≫
      (dmStackDerivedPullback g0 hX0 hXd).map E0.morphism =
      (dmStackDerivedPullback g0 hX0 hXd).map φ0 := by
    rw [← Functor.map_comp, hu0']
  have htail0 : eps0.inv ≫ (dmStackDerivedPullback g0 hX0 hXd).map u0.inv ≫
      comp0.hom ≫ E.morphism = ψ0 := by
    calc
      eps0.inv ≫ (dmStackDerivedPullback g0 hX0 hXd).map u0.inv ≫
          comp0.hom ≫ E.morphism =
        eps0.inv ≫ ((dmStackDerivedPullback g0 hX0 hXd).map u0.inv ≫
            (dmStackDerivedPullback g0 hX0 hXd).map E0.morphism) ≫
          (RelativeDmCotangentDescent hX0 hXd hB0 hCd p0 d g0 i0 e0
            E0.presentation E.presentation).val := by
          rw [hcomp0]
          simp only [Category.assoc]
      _ = eps0.inv ≫ (dmStackDerivedPullback g0 hX0 hXd).map φ0 ≫
          (RelativeDmCotangentDescent hX0 hXd hB0 hCd p0 d g0 i0 e0
            E0.presentation E.presentation).val := by
          rw [hmap0]
      _ = eps0.inv ≫ (eps0.hom ≫ ψ0) := by rw [← hEps0]
      _ = ψ0 := by rw [Iso.inv_hom_id_assoc]
  have hj' : j.inv ≫ ψ0 = ψ1 := by
    rw [← hj, Iso.inv_hom_id_assoc]
  calc
    ((dmStackDerivedPullback g1 hX1 hXd).mapIso u1 ≪≫ eps1 ≪≫ j.symm ≪≫
      eps0.symm ≪≫ ((dmStackDerivedPullback g0 hX0 hXd).mapIso u0).symm ≪≫
      comp0).hom ≫ E.morphism =
      (dmStackDerivedPullback g1 hX1 hXd).map u1.hom ≫ eps1.hom ≫ j.inv ≫
        eps0.inv ≫ (dmStackDerivedPullback g0 hX0 hXd).map u0.inv ≫
        comp0.hom ≫ E.morphism := by
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
          Functor.mapIso_inv, Category.assoc]
    _ = (dmStackDerivedPullback g1 hX1 hXd).map u1.hom ≫ eps1.hom ≫
      j.inv ≫ ψ0 := by
        rw [htail0]
    _ = (dmStackDerivedPullback g1 hX1 hXd).map u1.hom ≫ eps1.hom ≫ ψ1 := by
        rw [hj']
    _ = (dmStackDerivedPullback g1 hX1 hXd).map u1.hom ≫
      (dmStackDerivedPullback g1 hX1 hXd).map φ1 ≫
      (RelativeDmCotangentDescent hX1 hXd hB1 hCd p1 d g1 i1 e1
        E1.presentation E.presentation).val := by
        rw [← hEps1]
    _ = (dmStackDerivedPullback g1 hX1 hXd).map (u1.hom ≫ φ1) ≫
      (RelativeDmCotangentDescent hX1 hXd hB1 hCd p1 d g1 i1 e1
        E1.presentation E.presentation).val := by
        simp only [Functor.map_comp, Category.assoc]
    _ = (dmStackDerivedPullback g1 hX1 hXd).map E1.morphism ≫
      (RelativeDmCotangentDescent hX1 hXd hB1 hCd p1 d g1 i1 e1
        E1.presentation E.presentation).val := by
        rw [hu1]

end HodgeAtoms.Stack
