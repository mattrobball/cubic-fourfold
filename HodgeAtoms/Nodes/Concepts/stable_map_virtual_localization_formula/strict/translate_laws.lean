module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.from_labelled.api
public import HodgeAtoms.Nodes.Concepts.is_strict_coherent_action_comparison.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.comparison
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.labelled_translation.api
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option quotPrecheck false
local notation "J" G:max => (yonedaGrp.obj G).singleObjSection.toFunctor
local notation "F[" G "," B "]" => (J G).toPseudofunctor.comp B

section Translate

variable {S : Scheme.{u}} {G : Grp (Over S)}
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj G ⋙ forget₂ GrpCat MonCat ⋙
        MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (s : StrictSliceGroupAction G F[G,B])
    (τ : ∀ (x : (F[G,B]).CoGrothendieck) (g : (yonedaGrp.obj G).obj (op x.base)),
      (labelledTotalInclusion B (J G)).obj (s.totalObj x g) ⟶
        (labelledTotalInclusion B (J G)).obj x)

local notation "I_B" => labelledTotalInclusion B (J G)

/-- The labelled arrow of the strict translate by the unit is given by an equality of objects. -/
theorem strictTranslate_one
    (h1 : ∀ (x : (F[G,B]).CoGrothendieck) (h : s.totalObj x 1 = x),
      τ x 1 = (I_B).map (eqToHom h))
    {a x y : (F[G,B]).CoGrothendieck} {g : (yonedaGrp.obj G).obj (op x.base)}
    (κ : (I_B).obj a ⟶ (I_B).obj x) (hκ : IsStrictTranslate s τ x g κ) (hg : g = 1)
    (ha : a = s.totalObj x g) (h : a = y) (h' : x = y) :
    (I_B).map (eqToHom h) = κ ≫ (I_B).map (eqToHom h') := by
  subst hg ha h'
  have hk := eq_of_heq ((isStrictTranslate_iff s τ _ _ _).mp hκ)
  rw [hk, h1 x h, eqToHom_refl, CategoryTheory.Functor.map_id]
  exact (Category.comp_id _).symm

/-- Rearrangement of a composite of transports along equalities of objects. -/
private theorem transport_chain {C D : Type*} [Category* C] [Category* D] (I : C ⥤ D)
    {u v b z : C} (e₁ : u = v) (e₂ : b = b) (e₃ : z = z) (p : I.obj v ⟶ I.obj b)
    (q : I.obj b ⟶ I.obj z) (r : I.obj u ⟶ I.obj z)
    (h : p ≫ q = I.map (eqToHom e₁.symm) ≫ r) :
    I.map (eqToHom e₁) ≫ p ≫ I.map (eqToHom e₂) ≫ q = r ≫ I.map (eqToHom e₃) := by
  subst e₁
  simpa using h

/-- The labelled arrows of the strict translates by two points compose to the labelled arrow of the
strict translate by the product. -/
theorem strictTranslate_mul
    (hm : ∀ (x : (F[G,B]).CoGrothendieck) (g k : (yonedaGrp.obj G).obj (op x.base))
      (h : s.totalObj (s.totalObj x k) g = s.totalObj x (g * k)),
      τ (s.totalObj x k) g ≫ τ x k = (I_B).map (eqToHom h) ≫ τ x (g * k))
    {xr xb xm ar ab am : (F[G,B]).CoGrothendieck}
    {gr : (yonedaGrp.obj G).obj (op xr.base)} {gb : (yonedaGrp.obj G).obj (op xb.base)}
    {gm : (yonedaGrp.obj G).obj (op xm.base)}
    (κr : (I_B).obj ar ⟶ (I_B).obj xr) (κb : (I_B).obj ab ⟶ (I_B).obj xb)
    (κm : (I_B).obj am ⟶ (I_B).obj xm)
    (hr : IsStrictTranslate s τ xr gr κr) (hb : IsStrictTranslate s τ xb gb κb)
    (hk : IsStrictTranslate s τ xm gm κm)
    (ar' : ar = s.totalObj xr gr) (ab' : ab = s.totalObj xb gb) (am' : am = s.totalObj xm gm)
    (e₁ : am = ab) (e₂ : xb = ar) (e₃ : xm = xr)
    (hg : ∀ (h₁ : xr.base = xb.base) (h₂ : xr.base = xm.base),
      (yonedaGrp.obj G).map (eqToHom h₂).op gm = (yonedaGrp.obj G).map (eqToHom h₁).op gb * gr) :
    (I_B).map (eqToHom e₁) ≫ κb ≫ (I_B).map (eqToHom e₂) ≫ κr =
      κm ≫ (I_B).map (eqToHom e₃) := by
  subst e₃ ar' e₂ ab' am'
  have hid : ∀ z : (yonedaGrp.obj G).obj (op xm.base),
      (yonedaGrp.obj G).map (eqToHom (rfl : xm.base = xm.base)).op z = z := by
    intro z
    rw [eqToHom_refl, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hg' : gm = @HMul.hMul ((yonedaGrp.obj G).obj (op xm.base)) ((yonedaGrp.obj G).obj (op xm.base))
      ((yonedaGrp.obj G).obj (op xm.base)) _ gb gr :=
    (hid gm).symm.trans ((hg rfl rfl).trans (congrArg (fun z : (yonedaGrp.obj G).obj (op xm.base) => z * gr) (hid gb)))
  subst hg'
  have h₁ := eq_of_heq ((isStrictTranslate_iff s τ _ _ _).mp hr)
  have h₂ := eq_of_heq ((isStrictTranslate_iff s τ _ _ _).mp hb)
  have h₃ := eq_of_heq ((isStrictTranslate_iff s τ _ _ _).mp hk)
  subst h₁ h₂ h₃
  exact transport_chain (I_B) e₁ _ _ _ _ _ (hm xm gb gr e₁.symm)

end Translate

end HodgeAtoms
