module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.induced_cohomology_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.EquivariantVectorBundlePresentation
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.IsEquivariantDerivedHom.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.induced_transfer.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.presentation_linearization.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false
seal DerivedCategory.Q in
/-- Transport the projection from an equivariant presentation along an
equivariant derived map and a map out of its cohomology. -/
theorem EquivariantVectorBundlePresentation.topTerm_comp_equivariant
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    {hX : IsDeligneMumford X}
    {act : DmStackGroupAction (S := S) (G := G) X toBase}
    {hP : IsDeligneMumford (groupSchemeActionProduct G ⟨X, toBase⟩).X}
    {hT : IsDeligneMumford (tripDom (G := G) toBase)}
    {K : DerivedCategory.{u + 1} (DifferentialStackModules X)}
    {desc : EquivariantActionGroupoidDescent S G hX act K hP (smallEtaleHasDerivedCategory _)
      hT (smallEtaleHasDerivedCategory _)}
    (R : EquivariantVectorBundlePresentation hX act hP hT K desc)
    (n : ℤ) (hd : R.complex.d n (n + 1) = 0)
    (j : (CochainComplex.singleFunctor _ n).obj (R.complex.X n) ⟶ R.complex)
    (hj : j.f n = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n (R.complex.X n)).hom) :
    let p : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, toBase⟩).X X := groupSchemeActionProjectionPseudofunctor G ⟨X, toBase⟩
    let F := dmModulePullback p hX hP
    let A := dmModulePullback act.smul hX hP
    let H := DerivedCategory.homologyFunctor (DifferentialStackModules X) n
    let q := (DerivedCategory.singleFunctorCompHomologyFunctorIso (DifferentialStackModules X) n).inv.app (R.complex.X n) ≫
      H.map (DerivedCategory.Q.map j) ≫ H.map R.iso.hom
    ∀ {L : DerivedCategory.{u + 1} (DifferentialStackModules X)}
      (δ : EquivariantActionGroupoidDescent S G hX act L hP (smallEtaleHasDerivedCategory _)
        hT (smallEtaleHasDerivedCategory _)) (i : K ⟶ L),
      IsEquivariantDerivedHom hX act desc δ i →
      ∀ l : F.obj (H.obj L) ⟶ A.obj (H.obj L),
        @IsInducedCohomologyLinearization (groupSchemeActionProduct G ⟨X, toBase⟩).X X
          p act.smul hX hP (smallEtaleHasDerivedCategory X) (smallEtaleHasDerivedCategory _)
          L δ.descentIso.hom n l →
        ∀ {N : DifferentialStackModules X} (b : F.obj N ⟶ A.obj N) (e : H.obj L ⟶ N),
          F.map e ≫ b = l ≫ A.map e →
          F.map (q ≫ H.map i ≫ e) ≫ b = (R.lin n).lin.hom ≫ A.map (q ≫ H.map i ≫ e) := by
  intro p F A H q L δ i hi l hl N b e he
  obtain ⟨a, ha, hi'⟩ := hl.exists_source (α := desc.descentIso.hom) i
    ((isEquivariantDerivedHom_iff hX act desc δ i).mp hi)
  have hq : F.map q ≫ a = (R.lin n).lin.hom ≫ A.map q :=
    R.topTerm_equivariant n hd j hj a ha
  have hi'' : F.map (H.map i) ≫ l = a ≫ A.map (H.map i) := hi'
  rw [F.map_comp q, F.map_comp (H.map i), Category.assoc, Category.assoc, he,
    ← Category.assoc (F.map (H.map i)), hi'', Category.assoc a, ← Category.assoc (F.map q), hq,
    Category.assoc, A.map_comp q, A.map_comp (H.map i)]

end HodgeAtoms
