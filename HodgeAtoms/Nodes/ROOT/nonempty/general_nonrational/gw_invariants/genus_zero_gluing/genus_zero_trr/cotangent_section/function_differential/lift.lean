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
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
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
local notation "assoc" => Bicategory.associator (B := SchPseudofunctor.{0})
local notation "wl" => Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0})
local notation "wr" => Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
theorem naturalFunction_familyLift {A P M : StackInGroupoids.{0}}
    (s : StackInGroupoids.Hom M (schemeStack S₀)) (π : StackInGroupoids.Hom P M)
    (t : StackInGroupoids.Hom M P) (i : StackInGroupoids.Hom A P)
    (u : StackInGroupoids.Hom M A) (r : StackInGroupoids.Hom A (schemeStack 𝔸))
    (ff : ∀ T : Scheme.{0}, Nonempty (i.app ⟨op T⟩).toFunctor.FullyFaithful)
    (et : Cell(M,P;u.vcomp i,t)) (hr : r.vcomp (sm a₀) = (i.vcomp π).vcomp s)
    {S C N : Scheme.{0}} (p : C ⟶ S) (q : StackInGroupoids.Hom (schemeStack S) M)
    (v : StackInGroupoids.Hom (schemeStack C) P) (hv : IsTwoCartesian v (sm p) π q)
    (j : N ⟶ C) (σ : S ⟶ N) (e : Cell(schemeStack S,P;(sm (σ ≫ j)).vcomp v,q.vcomp t))
    (a : N ⟶ 𝔸) (ea : Cell(schemeStack N,schemeStack S₀;(sm a).vcomp (sm a₀),(sm (j ≫ p)).vcomp (q.vcomp s)))
    (y : A.toSchPseudofunctor.obj ⟨op N⟩) (ey : val(i,N,y) ≅ val(v,N,⟨⟨j⟩⟩))
    (hy : (val(r,N,y).down.as : N ⟶ 𝔸).appTop ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X) =
      a.appTop ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X)) :
    ∃ z : StackInGroupoids.Hom (schemeStack N) A,
      Nonempty (Cell(schemeStack N,P;z.vcomp i,(sm j).vcomp v)) ∧
      Nonempty (Cell(schemeStack N,M;z.vcomp (i.vcomp π),(sm (j ≫ p)).vcomp q)) ∧
      Nonempty (Cell(schemeStack S,A;(sm σ).vcomp z,q.vcomp u)) ∧
      Nonempty (Cell(schemeStack N,schemeStack 𝔸;z.vcomp r,sm a)) := by
  let E := StackInGroupoids.yonedaEquiv.{0}
  let z := (E N A).inverse.obj y
  let x := val(z,N,⟨⟨𝟙 N⟩⟩)
  let ex : x ≅ y := (E N A).counitIso.app y
  let η : Cell(schemeStack N,P;z.vcomp i,(sm j).vcomp v) := by
    apply (E N P).fullyFaithfulFunctor.preimageIso
    change val(i,N,x) ≅ val(v,N,val(sm j,N,⟨⟨𝟙 N⟩⟩))
    rw [schemeStackMap_app_id]
    exact (i.app ⟨op N⟩).toFunctor.mapIso ex ≪≫ ey
  obtain ⟨cv⟩ := IsTwoCartesian.twoCell hv
  let δ : Cell(schemeStack N,M;z.vcomp (i.vcomp π),(sm (j ≫ p)).vcomp q) :=
    (assoc z i π).symm ≪≫ wr η π ≪≫ assoc (sm j) v π ≪≫ wl (sm j) cv ≪≫
      (assoc (sm j) (sm p) q).symm ≪≫ wr (eqToIso (schemeStackMap_comp_eq j p).symm) q
  refine ⟨z,⟨η⟩,⟨δ⟩,?_,?_⟩
  · let γ : Cell(schemeStack S,P;((sm σ).vcomp z).vcomp i,(q.vcomp u).vcomp i) :=
      assoc (sm σ) z i ≪≫ wl (sm σ) η ≪≫ (assoc (sm σ) (sm j) v).symm ≪≫
        wr (eqToIso (schemeStackMap_comp_eq σ j).symm) v ≪≫ e ≪≫ wl q et.symm ≪≫ (assoc q u i).symm
    exact ⟨(E S A).fullyFaithfulFunctor.preimageIso
      ((ff S).some.preimageIso ((E S P).functor.mapIso γ))⟩
  · let β : Cell(schemeStack N,schemeStack S₀;(z.vcomp r).vcomp (sm a₀),(sm a).vcomp (sm a₀)) :=
      assoc z r (sm a₀) ≪≫ wl z (eqToIso hr) ≪≫ (assoc z (i.vcomp π) s).symm ≪≫
        wr δ s ≪≫ assoc (sm (j ≫ p)) q s ≪≫ ea.symm
    have hb : val(r,N,x).down.as ≫ a₀ = val(sm a,N,⟨⟨𝟙 N⟩⟩).down.as ≫ a₀ := by
      have h := (E N (schemeStack S₀)).functor.mapIso β
      exact Pseudofunctor.ofPresheaf.eq_of_hom h.hom
    rw [schemeStackMap_app_id] at hb
    have hx : val(r,N,x).down.as = val(r,N,y).down.as :=
      Pseudofunctor.ofPresheaf.eq_of_hom ((r.app ⟨op N⟩).toFunctor.map ex.hom)
    have he : val(r,N,x).down.as = a :=
      (affineLine_existsUnique_point N (a ≫ a₀) _).unique ⟨hb,by rw [hx]; exact hy⟩ ⟨rfl,rfl⟩
    refine ⟨(E N (schemeStack 𝔸)).fullyFaithfulFunctor.preimageIso (eqToIso ?_)⟩
    change val(r,N,x) = val(sm a,N,⟨⟨𝟙 N⟩⟩)
    rw [schemeStackMap_app_id]
    exact ULift.ext (Discrete.ext he)
end HodgeAtoms.Stack
