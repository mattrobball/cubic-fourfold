module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
public import Mathlib.CategoryTheory.Bicategory.EqToHom
public import Mathlib.CategoryTheory.Category.Cat

public noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v u

/-- The component of a strong transformation transported along an equality of
pseudofunctors is the transport of its component at the object level. -/
theorem eqToHom_pf_app
    {Bc : Type*} [Bicategory Bc] {P Q : Bc ⥤ᵖ Cat.{v, u}} (h : P = Q) (a : Bc) :
    (eqToHom h : P ⟶ Q).app a =
      eqToHom (congrArg (fun K : Bc ⥤ᵖ Cat.{v, u} => K.obj a) h) := by
  cases h
  rfl

/-- The naturality square of the strong transformation `eqToHom h` at `f`, as an
equality of 1-morphisms in the target bicategory. -/
theorem eqToHom_pf_nat_eq_fun
    {Bc : Type*} [Bicategory Bc] {P Q : Bc ⥤ᵖ Cat.{v, u}} (h : P = Q)
    {a b : Bc} (f : a ⟶ b) :
    P.map f ≫ (eqToHom h : P ⟶ Q).app b =
      (eqToHom h : P ⟶ Q).app a ≫ Q.map f := by
  cases h
  simp only [eqToHom_refl, Pseudofunctor.StrongTrans.categoryStruct_id_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The naturality isomorphism of the strong transformation `eqToHom h` is the
identity transport along its naturality square. -/
theorem eqToHom_pf_naturality_iso
    {Bc : Type*} [Bicategory Bc] {P Q : Bc ⥤ᵖ Cat.{v, u}} (h : P = Q)
    {a b : Bc} (f : a ⟶ b) :
    (eqToHom h : P ⟶ Q).naturality f =
      eqToIso (eqToHom_pf_nat_eq_fun h f) := by
  cases h
  simp only [eqToHom_refl]
  apply Iso.ext
  apply Cat.Hom₂.ext
  ext X
  simp only [CategoryTheory.eqToIso.hom,
    Pseudofunctor.StrongTrans.id_naturality_hom_app,
    CategoryTheory.eqToHom_refl]
  rfl

/-- A strong transformation `l : U ⟶ Q` is isomorphic to the transport of
`r : U ⟶ P` along `h : P = Q` once its components and naturality squares are
identified componentwise. -/
theorem strongTrans_iso_of_cast
    {Bc : Type*} [Bicategory Bc] {C : Type*} [Bicategory C]
    {U P Q : Bc ⥤ᵖ C} (h : P = Q)
    {l : U ⟶ Q} {r : U ⟶ P}
    (e : ∀ a, l.app a ≅ (cast (congrArg (fun X => U ⟶ X) h) r).app a)
    (hNat : ∀ {a b : Bc} (f : a ⟶ b),
      U.map f ◁ (e b).hom ≫ ((cast (congrArg (fun X => U ⟶ X) h) r).naturality f).hom =
        (l.naturality f).hom ≫ (e a).hom ▷ Q.map f) :
    Nonempty (l ≅ cast (congrArg (fun X => U ⟶ X) h) r) := by
  cases h
  exact ⟨Pseudofunctor.StrongTrans.isoMk e hNat⟩

/-- The naturality isomorphism of a transported strong transformation is
heterogeneously equal to the original one. -/
theorem cast_strongTrans_naturality_heq
    {Bc : Type*} [Bicategory Bc] {C : Type*} [Bicategory C]
    {U P Q : Bc ⥤ᵖ C} (h : P = Q) (r : U ⟶ P) {a b : Bc} (f : a ⟶ b) :
    HEq ((cast (congrArg (fun X => U ⟶ X) h) r).naturality f) (r.naturality f) := by
  cases h
  rfl

/-- A transported strong transformation is isomorphic to the composite with the
identity transport. -/
theorem cast_strongTrans_iso_eqToHom
    {Bc : Type*} [Bicategory Bc] {C : Type*} [Bicategory C]
    {U P Q : Bc ⥤ᵖ C} (h : P = Q) (r : U ⟶ P) :
    Nonempty (cast (congrArg (fun X => U ⟶ X) h) r ≅ r ≫ eqToHom h) := by
  cases h
  refine ⟨?_⟩
  exact (Bicategory.rightUnitor r).symm

end HodgeAtoms.Stack
