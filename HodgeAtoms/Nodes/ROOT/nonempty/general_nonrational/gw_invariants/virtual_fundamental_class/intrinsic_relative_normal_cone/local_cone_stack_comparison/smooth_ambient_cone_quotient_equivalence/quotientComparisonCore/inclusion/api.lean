module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O
local notation "Act" m:arg v:arg c:arg => Limits.prod.lift v c ≫ m
set_option quotPrecheck false in
local notation "RelativeLine" X:arg => Over.mk (𝔸(PUnit.{1}; X) ↘ X)

namespace ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

private lemma strongTrans_eq_of {B : Type*} [Bicategory B] {C : Type*} [Bicategory C]
    {F G : Pseudofunctor B C} (a b : Pseudofunctor.StrongTrans F G)
    (happ : a.app = b.app)
    (hnat : ∀ {x y : B} (f : x ⟶ y), HEq (a.naturality f) (b.naturality f)) : a = b := by
  cases a with | mk app nat nn ni nc =>
  cases b with | mk app' nat' nn' ni' nc' =>
  change app = app' at happ
  change (∀ {x y : B} (f : x ⟶ y), nat f ≍ nat' f) at hnat
  subst app'
  have hnat_eq : @nat = @nat' := by
    change (fun (x y : B) (f : x ⟶ y) => @nat x y f) =
      (fun (x y : B) (f : x ⟶ y) => @nat' x y f)
    funext x y f
    exact eq_of_heq (hnat f)
  subst hnat_eq
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma F_vcomp_incl : D.F.vcomp S.incl = S'.incl.vcomp D.push := by
  apply strongTrans_eq_of (D.F.vcomp S.incl) (S'.incl.vcomp D.push)
  · funext T
    rfl
  · intro T T' f
    apply heq_of_eq
    apply CategoryTheory.Iso.ext
    ext x
    have h1 := Pseudofunctor.StrongTrans.comp_naturality_hom_app (η := D.F) (θ := S.incl) (f := f) (X := x)
    have h2 := Pseudofunctor.StrongTrans.comp_naturality_hom_app (η := S'.incl) (θ := D.push) (f := f) (X := x)
    have h1' : ((D.F.vcomp S.incl).naturality f).hom.toNatTrans.app x =
        (D.push.naturality f).hom.toNatTrans.app x.obj := by
      refine h1.trans ?_
      simp only [ConeQuotientSetup.incl, Pseudofunctor.ObjectProperty.ι_naturality,
        Iso.refl_hom, CategoryTheory.Cat.Hom₂.id_app, ConeQuotientComparison.F]
      rfl
    have hincl_nat : (S'.incl.naturality f).hom = 𝟙 _ := by
      simp only [ConeQuotientSetup.incl, Pseudofunctor.ObjectProperty.ι_naturality, Iso.refl_hom]
      rfl
    have h2' : ((S'.incl.vcomp D.push).naturality f).hom.toNatTrans.app x =
        (D.push.naturality f).hom.toNatTrans.app x.obj := by
      refine h2.trans ?_
      simp only [hincl_nat, CategoryTheory.Cat.Hom.toNatTrans_id, NatTrans.id_app,
        CategoryTheory.Functor.map_id, Category.id_comp]
      rfl
    exact h1'.trans h2'.symm

end ConeQuotientComparison

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
