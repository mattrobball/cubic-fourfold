module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.cone_scheme_map_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.descent_transport

public section

open TopologicalSpace CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "SmallRing" P:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "H₀" => DerivedCategory.homologyFunctor _ (0 : ℤ)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- For a representable étale base change `i : S' ⟶ S`, the relative cotangent
descent comparison with source map the scheme-stack map of `𝟙 P` is an isomorphism. -/
@[blueprint "HodgeAtoms.Stack.descent_isIso_coneSchemeMapId_etaleBase"]
theorem descent_isIso_coneSchemeMapId_etaleBase
    {S S' : StackInGroupoids.{0}} {P : Scheme.{0}}
    (hP : IsDeligneMumford (schemeStack P))
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (t : StackInGroupoids.Hom (schemeStack P) S)
    (t' : StackInGroupoids.Hom (schemeStack P) S')
    (i : StackInGroupoids.Hom S' S)
    (cmu : ((schemeStackMap (𝟙 P) : StackInGroupoids.Hom (schemeStack P) (schemeStack P)) ≫ t :
      (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor) ≅ t' ≫ i)
    (etale : IsRepresentableWith (HoldsViaSome @Etale) i)
    (A : RelativeDmCotangentPresentation t)
    (A' : RelativeDmCotangentPresentation t')
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (SmallRing P)))] :
    IsIso (RelativeDmCotangentDescent hP hP hS hS' t t' (schemeStackMap (𝟙 P)) i cmu A A').val := by
  let c := coneSchemeMapId P
  let ii : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor := i
  let e2 : ((𝟙 (schemeStack P) : StackInGroupoids.Hom (schemeStack P) (schemeStack P)) ≫ t :
      (schemeStack P).toSchPseudofunctor ⟶ S.toSchPseudofunctor) ≅ t' ≫ ii :=
    Bicategory.whiskerRightIso c.symm t ≪≫ cmu
  have hEt : IsIso (RelativeDmCotangentDescent hP hP hS hS' t t' (𝟙 (schemeStack P)) ii e2 A A').val :=
    relativeDmCotangent_etaleBase_isIso hP hS hS' t t' i e2 etale A A'
  have hcompat :
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c t ≪≫ e2 =
        cmu ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) t' (Iso.refl ii) := by
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro V
    apply Cat.Hom₂.ext
    ext x
    simp [e2, Bicategory.whiskerRightIso, Bicategory.whiskerLeftIso]
    rw [Category.comp_id]
  have hT := cotangentDescentTwoCellTransport (f := t) (f' := t') hP hP hS hS'
    c (Iso.refl ii) cmu e2 hcompat A A'
  have hcomp : IsIso ((dmEtaleDerivedTwoMorphism hP hP c).inv.app (A.cotangentObject hP hS) ≫
      (RelativeDmCotangentDescent hP hP hS hS' t t' (schemeStackMap (𝟙 P)) ii cmu A A').val) := by
    rw [← hT]
    exact hEt
  exact IsIso.of_isIso_comp_left ((dmEtaleDerivedTwoMorphism hP hP c).inv.app (A.cotangentObject hP hS))
    (RelativeDmCotangentDescent hP hP hS hS' t t' (schemeStackMap (𝟙 P)) ii cmu A A').val


end HodgeAtoms.Stack
