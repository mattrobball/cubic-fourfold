module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.Basic.Complex.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.function_differential.coordinate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.open_cotangent
import HodgeAtoms.Nodes.def.stack_layer.representable_open_immersion_is_etale
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed.open_immersion_fibre
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The affine line over the complex numbers. -/
local notation "𝔸" => Spec (CommRingCat.of (Polynomial ℂ))
/-- The affine line over the complex numbers, as a scheme over its base. -/
local notation "a₀" => Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))
local notation "dm" => schemeStack_isDeligneMumford
local notation "sm" => HodgeAtoms.schemeStackMap
set_option quotPrecheck false
/-- The value of a map of stacks at an object. -/
local notation "val(" f "," T "," x ")" => (Pseudofunctor.StrongTrans.app f ⟨op T⟩).toFunctor.obj x
/-- An isomorphism of two maps of stacks. -/
local notation "Cell(" X "," Z ";" f "," g ")" => @Iso (StackInGroupoids.toSchPseudofunctor X ⟶
  StackInGroupoids.toSchPseudofunctor Z) Pseudofunctor.StrongTrans.homCategory f g
attribute [local instance] CategoryTheory.uliftCategory
theorem naturalFunction_openChart {P M : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hP : IsDeligneMumford P) (s : StackInGroupoids.Hom M (schemeStack S₀)) (π : StackInGroupoids.Hom P M)
    (t : StackInGroupoids.Hom M P) (O : ∀ T : Scheme.{0}, P.toSchPseudofunctor.obj ⟨op T⟩ → T.Opens)
    (w : ∀ (T : Scheme.{0}) (x : P.toSchPseudofunctor.obj ⟨op T⟩), O T x = ⊤ → Γ(T, ⊤))
    (contains : ∀ (T : Scheme.{0}) (m : M.toSchPseudofunctor.obj ⟨op T⟩), O T val(t,T,m) = ⊤)
    (inv : ∀ (T : Scheme.{0}) (x y : P.toSchPseudofunctor.obj ⟨op T⟩), (x ⟶ y) →
      O T x = O T y ∧ ∀ hx hy, w T x hx = w T y hy)
    (nat : ∀ (T V : Scheme.{0}) (f : V ⟶ T) (x : P.toSchPseudofunctor.obj ⟨op T⟩),
      O V ((P.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) = f ⁻¹ᵁ O T x ∧
        ∀ hx hy, w V ((P.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) hy = f.appTop (w T x hx)) :
    ∃ (A : StackInGroupoids.{0}) (hA : IsDeligneMumford A)
      (i : StackInGroupoids.Hom A P) (u : StackInGroupoids.Hom M A)
      (r : StackInGroupoids.Hom A (schemeStack 𝔸)),
      IsRepresentableWith (HoldsViaSome @Etale) i ∧
      (∀ T : Scheme.{0}, Nonempty (i.app ⟨op T⟩).toFunctor.FullyFaithful) ∧
      Nonempty (Cell(M,P;u.vcomp i,t)) ∧
      Nonempty (stackSectionCotangentModule hM hP π t ≅ stackSectionCotangentModule hM hA (i.vcomp π) u) ∧
      r.vcomp (sm a₀) = (i.vcomp π).vcomp s ∧
      ∀ (T : Scheme.{0}) (x : P.toSchPseudofunctor.obj ⟨op T⟩) (hx : O T x = ⊤),
        ∃ y : A.toSchPseudofunctor.obj ⟨op T⟩, Nonempty (val(i,T,y) ≅ x) ∧
          (val(r,T,y).down.as : T ⟶ 𝔸).appTop ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X) =
            w T x hx := by
  obtain ⟨A,hA,i,u,hi,image,et,ec⟩ := exists_open_cotangent_neighbourhood hM hP π t O
    (fun T x y e => (inv T x y e.hom).1) (fun T V f x => (nat T V f x).1) contains
  have top (T : Scheme.{0}) (y : A.toSchPseudofunctor.obj ⟨op T⟩) : O T val(i,T,y) = ⊤ :=
    (image T _).mp ⟨y,⟨Iso.refl _⟩⟩
  let W := fun (T : Scheme.{0}) (y : A.toSchPseudofunctor.obj ⟨op T⟩) => w T val(i,T,y) (top T y)
  obtain ⟨r,hr,hw⟩ := naturalFunction_affineLine ((i.vcomp π).vcomp s) W
    (fun T x y g => (inv T _ _ ((i.app ⟨op T⟩).toFunctor.map g)).2 _ _) (by
      intro T V f x
      have e := inv V _ _ ((i.naturality f.op.toLoc).hom.toNatTrans.app x)
      have h := e.1.symm.trans (top V _)
      exact (e.2 (top V _) h).trans ((nat T V f _).2 (top T x) h))
  refine ⟨A,hA,i,u,r,isRepresentableWith_etale_of_representableOpenImmersion hi,?_,et,ec,hr,?_⟩
  · intro T
    obtain ⟨hf,hg⟩ := representableOpenImmersion_fibre_fullyFaithful i hi T
    exact ⟨Functor.FullyFaithful.ofFullyFaithful _⟩
  · intro T x hx
    obtain ⟨y,⟨e⟩⟩ := (image T x).mpr hx
    exact ⟨y,⟨e⟩,(hw T y).trans ((inv T _ _ e.hom).2 _ _)⟩
end HodgeAtoms.Stack
